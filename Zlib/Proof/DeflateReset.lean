import Zlib.Proof.TreesBuild
import Zlib.Proof.DeflateStateInit

/-!
# Verified `FrozenCallSpec`s for `putShortMSB`, `flush_pending`, `deflateResetKeep`, `deflateReset`
(`Zlib.Proof.DeflateReset`)

## Frozen-predicate discrepancies

* `PutShortMSBPre` does not constrain `bi_valid` or `sym_next`. With `bi_valid ≥ 8` and
  `pending + 2 = pending_buf_size`, the `DeflateStateInv` clause
  `8 ≤ bi_valid → pending + 1 ≤ pending_buf_size` fails after `pending += 2`; with `sym_next > 0`
  and `pending + 2 > lit_bufsize` the two bytes overwrite live `sym_buf` symbols and break
  `DeflateSymTreeInv`. `PutShortMSBPre2` adds exactly
  `bi_valid < 8 ∧ (sym_next = 0 ∨ pending + 2 ≤ lit_bufsize)` (true at every `deflate` call site:
  header states have `status < 113`, the trailer follows `bi_windup` + `init_block`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (BitStreamHeap BV16 deflateCore_bitStream_setup fd_pending
  internalStateSchemaComplete_of_init localEffect_tighten_of_framePreserved cmpOrd_gt_true cmpOrd_gt_false
  cmpOrd_eq_true cmpOrd_eq_false localEffect_of_mem_ext
  deflateStateInv_congr_all stackSlotExt_deflateStateInv stackSlotExt_deflateStateInv_back
  stackSlotExt_drop_deflateStateInv FramePreserved.dropBlks_step StackPostPreserved.dropBlks_step)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. `putShortMSB` -/

/-- Corrected precondition for `putShortMSB` (`PutShortMSBPre` plus `bi_valid < 8` and the
`sym_buf` non-overlap condition). -/
def PutShortMSBPre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr bval strmPtr sb soff dw pend pbsz bv,
    args = [sPtr, .int .u32 bval] ∧ sPtr = .ptr dw.stBid 0 ∧
    strmPtr = .ptr sb soff ∧ DeflateStateInv prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    pend + 2 ≤ pbsz ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧ bv < 8 ∧
    (readNatField? prog.tags m sPtr "internal_state" "sym_next" = some 0 ∨
      ∃ litBuf, readNatField? prog.tags m sPtr "internal_state" "lit_bufsize" = some litBuf ∧
        pend + 2 ≤ litBuf)

theorem PutShortMSBPre2.toPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : PutShortMSBPre2 prog gEnv m0 os0 m os args) : PutShortMSBPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, sPtr, bval, strmPtr, sb, soff, dw, pend, pbsz, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
  exact ⟨hlib, sPtr, bval, strmPtr, sb, soff, dw, pend, pbsz, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem hrv_u16_loop' {tags : TypeEnv} {mInit m : Mem} {b : BlockId}
    (hrv : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal tags m b (Int64.ofNat off) (.int .u16) = Sem.readVal tags mInit b (Int64.ofNat off) (.int .u16))
    {base n : Nat} (hlo : 212 ≤ base) (hhi : base + 4 * n + 2 ≤ 5900)
    (hold : ∀ i < n, ∃ fc dl : BitVec 16,
      Sem.readVal tags mInit b (Int64.ofNat (base + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags mInit b (Int64.ofNat (base + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) :
    ∀ i < n, ∃ fc dl : BitVec 16,
      Sem.readVal tags m b (Int64.ofNat (base + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags m b (Int64.ofNat (base + 4 * i + 2)) (.int .u16) = some (.int .u16 dl) := by
  intro i hi
  rcases hold i hi with ⟨fc, dl, h1, h2⟩
  exact ⟨fc, dl, (hrv (base + 4 * i) (by omega) (by omega)).trans h1,
    (hrv (base + 4 * i + 2) (by omega) (by omega)).trans h2⟩

private def putShortMSBAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_putShortMSB.body

private theorem putShortMSBAnn_erase :
    putShortMSBAnn.erase = deflateTU_fn_putShortMSB.body :=
  erase_annotateCStmt {} deflateTU_fn_putShortMSB.body

private theorem not_mem_bs_of_heap_dr {bs : List BlockId} {m_clean m : Mem} {b : BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hheap : ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap) : b ∉ bs := fun hm => by
  obtain ⟨sb, hsb, hsk⟩ := hslot.is_stack b hm
  obtain ⟨hb0, hhb0, hhk0⟩ := hheap
  rw [hhb0] at hsb; cases hsb; rw [hhk0] at hsk; cases hsk

/-- Assemble `FrozenPutShortMSBPost` from the final `BitStreamHeap`. -/
private theorem putShortMSB_post {prog : Prog} {gEnv : Env} {m0 m m2 : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bval : BitVec 32}
    {pend pbsz bv : Nat} {biBuf : BV16}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hsb : sb ∉ dw.ownedList)
    (hpo : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hpbsz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hbv8 : bv < 8)
    (hsym : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∨
      ∃ litBuf, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
        pend + 2 ≤ litBuf)
    (sh : BitStreamHeap prog.tags m os m2 os dw.stBid dw.pbufBid pbsz pend (pend + 1 + 1) biBuf bv
      ["pending", "pending"]) :
    FrozenPutShortMSBPost prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .u32 bval] .void m2 os := by
  have hinv' := sh.to_deflateStateInv h hinv.1 hinv.2.toRestTail hsb
    (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl <;> simp)
    hpbsz hpend (fun _ => hpo)
    (fun _ => hsym.imp id (fun ⟨lb, hlb, hle⟩ => ⟨lb, hlb, by omega⟩))
    hbv8 (fun hc => by simp at hc)
  have hcomp := internalStateSchemaComplete_of_init h
  obtain ⟨sblk0, hsblk0, hsk0, _⟩ := hinv.1.2.1
  have hpb_heap : ∃ pb, m.blocks dw.pbufBid = some pb ∧ pb.kind = .heap := by
    obtain ⟨pb, hpb, hpk, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
    exact ⟨pb, hpb, hpk⟩
  have hplt : pend + 1 + 1 < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
  have hpend'_rd : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" =
      some (pend + 2) := by
    unfold readNatField?
    rw [sh.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt hplt]
  refine ⟨⟨rfl, rfl, sh.libGlobalsOk hlib, .ptr dw.stBid 0, bval, .ptr sb soff, dw, pend,
      rfl, rfl, hinv, hinv', hpend, hpend'_rd,
      fun fld hne => sh.readField?_unchanged hcomp hsblk0 (by simp [hne]),
      sh.framePreserved (fun b hb => hb.imp id (·.2)),
      sh.stackPostPreserved ⟨sblk0, hsblk0, hsk0⟩ hpb_heap, sh.noHeapLeak⟩,
    dw, rfl, sh.eff_blocks_both⟩

private theorem putShortMSB_val_shr {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {stBid pbufBid : BlockId} {sv : Val} {bval : BitVec 32} {m1 : Mem} {os : OSState}
    (hne : stBid ≠ pbufBid) :
    vcExprR prog cfg contracts baseEnv
      { regs := [("b", Val.int IntKind.u32 bval, CTy.typedef "uInt" (CTy.int IntKind.u32)),
          ("s", sv, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)],
        stack := [], mem := m1, os := os }
      [] [(stBid, Int64.ofInt 40, 8)]
      (CExpr.cast (CTy.typedef "Byte" (CTy.int IntKind.u8))
        (CExpr.binary BinOp.shr (CExpr.var "b") (CExpr.lit 8)).paren).paren.paren
      fun rv _ s2 _ mh2 =>
        s2 =
          { regs := [("b", Val.int IntKind.u32 bval, CTy.typedef "uInt" (CTy.int IntKind.u32)),
              ("s", sv, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)],
            stack := [], mem := m1, os := os } ∧
        (∀ p ∈ mh2, p.1 ≠ pbufBid) ∧ ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv := by
  rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, 
     beq_self_eq_true, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  dsimp only [IntKind.promote, IntKind.signed, IntKind.bits, valIntNum]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  simp only [vcCast, vcPureCast?, valIntNum, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
    Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne, .u8, _, rfl⟩

private theorem putShortMSB_val_and {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {stBid pbufBid : BlockId} {sv : Val} {bval : BitVec 32} {m1 : Mem} {os : OSState}
    (hne : stBid ≠ pbufBid) :
    vcExprR prog cfg contracts baseEnv
      { regs := [("b", Val.int IntKind.u32 bval, CTy.typedef "uInt" (CTy.int IntKind.u32)),
          ("s", sv, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)],
        stack := [], mem := m1, os := os }
      [] [(stBid, Int64.ofInt 40, 8)]
      (CExpr.cast (CTy.typedef "Byte" (CTy.int IntKind.u8))
        (CExpr.binary BinOp.bitAnd (CExpr.var "b") (CExpr.lit 255 .i32 .none .hex none)).paren).paren.paren
      fun rv _ s2 _ mh2 =>
        s2 =
          { regs := [("b", Val.int IntKind.u32 bval, CTy.typedef "uInt" (CTy.int IntKind.u32)),
              ("s", sv, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)],
            stack := [], mem := m1, os := os } ∧
        (∀ p ∈ mh2, p.1 ≠ pbufBid) ∧ ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv := by
  rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, 
     beq_self_eq_true, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  refine ⟨trivial, ?_⟩
  simp only [vcCast, vcPureCast?, valIntNum, CTy.isVoid, CTy.unqual, CTy.intKind?,
    Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne, .u8, _, rfl⟩

theorem putShortMSB_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      deflateTU_fn_putShortMSB putShortMSBAnn
      (PutShortMSBPre2 prog gEnv m0 os0)
      (FrozenPutShortMSBPost prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, sPtr, bval, strmPtr, sb, soff, dw, pend, pbsz, bv, rfl, rfl, rfl,
    hinv, hsb, hpo, hpend, hpbsz, hle, hbv, hbv8, hsym⟩
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    deflateCore_bitStream_setup h hinv.1 hpend hbv hpbsz
  have sh := BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  dsimp only [deflateTU_fn_putShortMSB, putShortMSBAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine sh.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1 _ hs1 => ?_) (fun m1 sh1 => ?_)
  · exact putShortMSB_val_shr hne
  · dsimp only; rw [vcStmtListGen_singleton_mk]
    refine sh1.vc_put_byte (by reg_lookup_tac) (by omega) (fun m2 _ hs2 => ?_) (fun m2 sh2 => ?_)
    · exact putShortMSB_val_and hne
    · dsimp only [SymState.exitBlock, SymState.exitFn]
      simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      exact putShortMSB_post h hlib hinv hsb hpo hpend hpbsz hbv8 hsym sh2

/-- Verified `FrozenCallSpec` for `putShortMSB` against the corrected `PutShortMSBPre2`. -/
noncomputable def putShortMSBSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_putShortMSB
      (PutShortMSBPre2 prog gEnv m0 os0) (FrozenPutShortMSBPost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    deflateTU_fn_putShortMSB putShortMSBAnn
    (PutShortMSBPre2 prog gEnv m0 os0) (FrozenPutShortMSBPost prog gEnv m0 os0)
    h.prog_fns_putShortMSB putShortMSBAnn_erase
    (fun p hp => by simp [deflateTU_fn_putShortMSB] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff ?hext ?hpre ?hdrop (putShortMSB_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot _
      ⟨⟨_, _, _, _, _, _, dw, _, _, _, hinv_m, _, _, _, _, hfp, _, _⟩, _, _, heff⟩
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap_dr hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
    obtain ⟨pb0, hpb0, hpk0, _⟩ := hinv_m.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
    have hpb_not : dw.pbufBid ∉ bs := not_mem_bs_of_heap_dr hslot ⟨pb0, hpb0, hpk0⟩
    refine ⟨[], fun b => b = dw.stBid ∨ b = dw.pbufBid, fun _ => False, fun _ => False,
      localEffect_tighten_of_framePreserved heff hfp,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, ?_⟩⟩
    rintro (rfl | rfl)
    · exact hst_not hx
    · exact hpb_not hx
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨⟨hrv, hos, hlib', sPtr, bval, strmPtr, dw, pend, harg, hsp, hinv0, hinv1,
        hp0, hp1, hun, hfp, hspost, hnhl⟩, dw2, harg2, heff⟩
    rcases hsp with rfl
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv1.1.2.2.1; simp [readField?] at this
    exact ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib', .ptr dw.stBid 0, bval, .ptr sb soff, dw,
        pend, harg, rfl, hinv0, deflateStateInv_congr_all hblks hinv1,
        hp0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hp1,
        fun fld hnf => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hun fld hnf),
        FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hnb hblks hspost,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
      dw2, harg2, localEffect_of_mem_ext heff hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlib, sPtr, bval, strmPtr, sb, soff, dw, pend, pbsz, bv, rfl, rfl, rfl, hinv, hsb,
        hpo, hpend, hpbsz, hle, hbv, hbv8, hsym⟩
    have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hinv.1.2.1.choose_spec.1)
    exact ⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, bval, .ptr sb soff, sb, soff, dw, pend, pbsz, bv,
      rfl, rfl, rfl, stackSlotExt_deflateStateInv h hslot hinv, hsb,
      (readField?_congr_block prog.tags hst_eq).trans hpo,
      (readNatField?_congr_block prog.tags hst_eq).trans hpend,
      (readNatField?_congr_block prog.tags hst_eq).trans hpbsz, hle,
      (readNatField?_congr_block prog.tags hst_eq).trans hbv, hbv8,
      hsym.imp (fun h1 => (readNatField?_congr_block prog.tags hst_eq).trans h1)
        (fun ⟨lb, hlb, hl⟩ => ⟨lb, (readNatField?_congr_block prog.tags hst_eq).trans hlb, hl⟩)⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk
      ⟨hlib_c, _, _, _, sb_c, soff_c, dw_c, _, _, _, harg_c, rfl, rfl, hinv_c, _⟩
      ⟨⟨hrv, hos, hlib_a, sPtr, bval, strmPtr, dw, pend, harg, hsp, hinv_m, hinv_a,
        hp_m, hp_a, hun, hfp, hspost, hnhl⟩, _, _, heff⟩
    rcases hsp with rfl
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap_dr hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
    have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hslot.agree dw.stBid hst_not
    have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
      dropBlks_blocks_not_mem m_after bs hst_not
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv_m.1.2.2.1; simp [readField?] at this
    have hsb_not : sb ∉ bs := by
      have hst_eq_c : dw.stBid = dw_c.stBid := by
        rw [harg_c] at harg; injection harg with hp; exact ((Val.ptr.inj hp).1).symm
      have hstrm_eq : (.ptr sb soff : Val) = .ptr sb_c soff_c := by
        have h1 := hinv_m.1.2.2.2.2.2.2.2.1
        rw [hst_eq_c, readField?_congr_block prog.tags
          (hslot.agree dw_c.stBid (hslot.not_mem_of_some hinv_c.1.2.1.choose_spec.1))] at h1
        exact Option.some.inj (h1.symm.trans hinv_c.1.2.2.2.2.2.2.2.1)
      injection hstrm_eq with hsb_eq _; subst hsb_eq
      exact hslot.not_mem_of_some
        (Option.isSome_iff_exists.mp (Zlib.Proof.TreesCore.DeflateStateInvCore.strm_blk_some h hinv_c.1)).choose_spec
    have hinv_c' := stackSlotExt_deflateStateInv_back hslot hsb_not hinv_m
    have hinv_d := stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinv_a
    have hlib_d := hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a)
    have heff_d := (localEffect_tighten_of_framePreserved heff hfp).post_drop hslot (fun _ _ h => h)
    exact ⟨⟨hrv, hos, hos ▸ hlib_d, .ptr dw.stBid 0, bval, .ptr sb soff, dw, pend,
        harg, rfl, hinv_c', hinv_d,
        (readNatField?_congr_block prog.tags hst_c.symm).trans hp_m,
        (readNatField?_congr_block prog.tags hst_d).trans hp_a,
        fun fld hnf => (readField?_congr_block prog.tags hst_d).trans
          ((hun fld hnf).trans (readField?_congr_block prog.tags hst_c)),
        FramePreserved.dropBlks_step hslot hfp, StackPostPreserved.dropBlks_step hslot hspost,
        hslot.drop_noHeapLeak hnhl⟩,
      dw, by rw [harg]; rfl, heff_d⟩

/-! ## 2. `flush_pending` -/

/-- Invariant transfer when only `pending` / `pending_out` of `internal_state` and client fields
of `z_stream_s` changed (all owned buffers byte-identical). -/
theorem deflateStateInv_pending_frame {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {pOutOff' pending' : Nat}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hs_st : readField? tags m2 (.ptr sb soff) "z_stream_s" "state" =
      readField? tags m1 (.ptr sb soff) "z_stream_s" "state")
    (hs_za : readField? tags m2 (.ptr sb soff) "z_stream_s" "zalloc" =
      readField? tags m1 (.ptr sb soff) "z_stream_s" "zalloc")
    (hs_zf : readField? tags m2 (.ptr sb soff) "z_stream_s" "zfree" =
      readField? tags m1 (.ptr sb soff) "z_stream_s" "zfree")
    (hs_op : readField? tags m2 (.ptr sb soff) "z_stream_s" "opaque" =
      readField? tags m1 (.ptr sb soff) "z_stream_s" "opaque")
    (hs_ad : readNatField? tags m2 (.ptr sb soff) "z_stream_s" "adler" =
      readNatField? tags m1 (.ptr sb soff) "z_stream_s" "adler")
    (hwin_eq : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprev_eq : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhead_eq : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbuf_eq : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst_meta : ∀ s0, m1.blocks dw.stBid = some s0 →
      ∃ s1, m2.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hrf_un : ∀ fld, (fld != "pending" && fld != "pending_out") = true →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat) (ty : CTy), 212 ≤ off → off < 5968 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hnew : ∃ pOutOff pending biValid,
      readField? tags m1 (.ptr dw.stBid 0) "internal_state" "pending_out" =
        some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) ∧
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some pending ∧
      readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some biValid ∧
      biValid < 8 ∧ pOutOff < 2 ^ 63 ∧ pOutOff' + pending' ≤ pOutOff + pending ∧
      (pending' = 0 → pOutOff' = 0) ∧
      (pending' ≠ 0 → pOutOff ≤ pOutOff' ∧ pOutOff' + pending' = pOutOff + pending))
    (hpo' : readField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff')))
    (hpd' : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some pending') :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw := by
  have hrn_un : ∀ fld, (fld != "pending" && fld != "pending_out") = true →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readNatField?; rw [hrf_un fld hnf]
  have hri_un : ∀ fld, (fld != "pending" && fld != "pending_out") = true →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readIntField?; rw [hrf_un fld hnf]
  have hrv_u16 : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u16) := fun off h1 h2 => hrv off _ h1 (by omega)
  rcases hinv with ⟨hc, hbase, hstrict, hidle⟩
  obtain ⟨pOutOff, pending, biValid, hpo, hpd, hbv, hbv8, hlt2, hle, hz, hnz⟩ := hnew
  have hsymt : DeflateSymTreeInv tags m2 dw := by
    rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
      ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt, hdt, hblt⟩
    refine ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hrn_un "lit_bufsize" rfl).trans h1, (hrn_un "sym_next" rfl).trans h2,
      (hrn_un "opt_len" rfl).trans h3, (hrn_un "static_len" rfl).trans h4,
      hpbuf_eq.trans hp, ho, hs, hm, hd, ?_, ?_, ?_⟩
    · intro i hi; rw [hrv _ _ (by omega) (by omega)]; exact hlt i hi
    · intro i hi; rw [hrv _ _ (by omega) (by omega)]; exact hdt i hi
    · intro i hi; rw [hrv _ _ (by omega) (by omega)]; exact hblt i hi
  have hpbuf_new : ∃ litBuf pbufSize pOutOff pending symNext symEnd optLen staticLen matches_ biBuf biValid biUsed pblk,
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbufSize ∧
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending_buf" = some (.ptr dw.pbufBid 0) ∧
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some pending ∧
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_buf" = some (.ptr dw.pbufBid (Int64.ofNat litBuf)) ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_end" = some symEnd ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "opt_len" = some optLen ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "static_len" = some staticLen ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "bi_buf" = some biBuf ∧
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some biValid ∧
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "bi_used" = some biUsed ∧
      128 ≤ litBuf ∧ litBuf ≤ 32768 ∧
      pbufSize = 4 * litBuf ∧ symEnd = (litBuf - 1) * 3 ∧ symNext ≤ symEnd ∧
      pOutOff + pending ≤ pbufSize ∧ 0 ≤ biValid ∧ biValid ≤ 16 ∧
      (pending = 0 → pOutOff = 0) ∧ (8 ≤ biValid → pOutOff = 0) ∧
      (16 ≤ biValid → pending + 2 ≤ pbufSize) ∧ (8 ≤ biValid → pending + 1 ≤ pbufSize) ∧
      m2.blocks dw.pbufBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
      pbufSize ≤ pblk.size ∧ 1 ≤ pblk.align ∧
      (∀ j < pending, ∃ u : UInt8, pblk.bytes (pOutOff + j) = .byte u) ∧
      (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u) := by
    rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
    have hpo_eq : pOutOff = po := by
      rw [r4] at hpo
      have h0 := congrArg Int64.toInt (Val.ptr.inj (Option.some.inj hpo)).2
      have hlt1 : po < 2 ^ 63 := by omega
      rw [int64_ofNat_toInt_dw hlt1, int64_ofNat_toInt_dw hlt2] at h0
      omega
    subst hpo_eq
    have hpd_eq : pending = pd := Option.some.inj (hpd.symm.trans r5)
    subst hpd_eq
    have hbv_eq : biValid = bv := Option.some.inj (hbv.symm.trans r13)
    subst hbv_eq
    refine ⟨lb, pbs, pOutOff', pending', sn, se, ol, sl, mt, bb, biValid, bu, pblk,
      (hrn_un "lit_bufsize" rfl).trans r1, (hrn_un "pending_buf_size" rfl).trans r2,
      (hrf_un "pending_buf" rfl).trans r3, hpo', hpd',
      (hrf_un "sym_buf" rfl).trans r6, (hrn_un "sym_next" rfl).trans r7,
      (hrn_un "sym_end" rfl).trans r8, (hrn_un "opt_len" rfl).trans r9,
      (hrn_un "static_len" rfl).trans r10, (hrn_un "matches" rfl).trans r11,
      (hrn_un "bi_buf" rfl).trans r12, (hri_un "bi_valid" rfl).trans r13,
      (hri_un "bi_used" rfl).trans r14,
      k1, k2, k3, k4, k5, by omega, k7, k8, hz, fun h => by omega, fun h => by omega, fun h => by omega,
      hpbuf_eq.trans pb1, pb2, pb3, pb4, pb5, ?_, pb7⟩
    intro j hj
    by_cases hp0 : pending' = 0
    · omega
    · have := hnz hp0
      obtain ⟨u, hu⟩ := pb6 (pOutOff' - pOutOff + j) (by omega)
      exact ⟨u, by rw [show pOutOff' + j = pOutOff + (pOutOff' - pOutOff + j) by omega]; exact hu⟩
  refine ⟨⟨hc.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpbuf_new, ?_, ?_,
    hrv_u16_loop' hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrv_u16_loop' hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrv_u16_loop' hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, ?_, ?_, hsymt⟩, ?_, ?_, ?_⟩
  · rcases hc.2.1 with ⟨sb0, hsb0, hk0, hp0, hsz0, hal0⟩
    obtain ⟨sb1, hsb1, hsz1, hal1, hp1, hk1⟩ := hst_meta sb0 hsb0
    exact ⟨sb1, hsb1, hk1.trans hk0, hp1.trans hp0, hsz1 ▸ hsz0, hal1 ▸ hal0⟩
  · exact hs_st.trans hc.2.2.1
  · exact hs_za.trans hc.2.2.2.1
  · exact hs_zf.trans hc.2.2.2.2.1
  · rcases hc.2.2.2.2.2.1 with ⟨op, hop, h⟩; exact ⟨op, hs_op.trans hop, h⟩
  · rcases hc.2.2.2.2.2.2.1 with ⟨ad, had⟩; exact ⟨ad, hs_ad.trans had⟩
  · exact (hrf_un "strm" rfl).trans hc.2.2.2.2.2.2.2.1
  · rcases hc.2.2.2.2.2.2.2.2.1 with ⟨st, hst, hm⟩; exact ⟨st, (hri_un "status" rfl).trans hst, hm⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.1 with ⟨w, hw1, hlo, hhi⟩; exact ⟨w, (hri_un "wrap" rfl).trans hw1, hlo, hhi⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.1 with ⟨g, hg, h⟩; exact ⟨g, (hrf_un "gzhead" rfl).trans hg, h⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gi, me, lf, lv, st, h1, h2, h2e, h3, h4, h4l, h4h, h5, h5l, h5h⟩
    exact ⟨gi, me, lf, lv, st, (hrn_un "gzindex" rfl).trans h1, (hrn_un "method" rfl).trans h2, h2e,
      (hri_un "last_flush" rfl).trans h3, (hri_un "level" rfl).trans h4, h4l, h4h,
      (hri_un "strategy" rfl).trans h5, h5l, h5h⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm, hwins, hwinp, hwinH, hprevp, hprevH, hprevBA, hprevNP, hhash, hmatch⟩
    refine ⟨wb, ws, wm, wins,
      (hrn_un "w_bits" rfl).trans hw1, (hrn_un "w_size" rfl).trans hw2,
      (hrn_un "w_mask" rfl).trans hw3, (hrn_un "window_size" rfl).trans hw4,
      hwb1, hwb2, hws, hwm, hwins,
      (hrf_un "window" rfl).trans hwinp, hwinH.congr_blocks hwin_eq,
      (hrf_un "prev" rfl).trans hprevp, hprevH.congr_blocks hprev_eq,
      fun blk hb => hprevBA blk (hprev_eq ▸ hb), hprevNP.congr_block hprev_eq, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, hi1, hi2, hi3, hi4, hi5, hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih, hhp, hhb, hhk, hhpr, hhsz, hhal, hhba, hhrd⟩
      refine ⟨ih, hb, hs, hm, hsh, hblk,
        (hrn_un "ins_h" rfl).trans hi1, (hrn_un "hash_bits" rfl).trans hi2,
        (hrn_un "hash_size" rfl).trans hi3, (hrn_un "hash_mask" rfl).trans hi4,
        (hrn_un "hash_shift" rfl).trans hi5,
        hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
        (hrf_un "head" rfl).trans hhp, hhead_eq.trans hhb, hhk, hhpr, hhsz, hhal, hhba, ?_⟩
      intro i hi; rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hhrd i hi
    · rcases hmatch with ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwb_eq, hwcon⟩
      exact ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        (hri_un "block_start" rfl).trans f1, (hrn_un "match_length" rfl).trans f2,
        (hrn_un "prev_match" rfl).trans f3, (hri_un "match_available" rfl).trans f4,
        (hrn_un "strstart" rfl).trans f5, (hrn_un "match_start" rfl).trans f6,
        (hrn_un "lookahead" rfl).trans f7, (hrn_un "prev_length" rfl).trans f8,
        (hrn_un "max_chain_length" rfl).trans f9, (hrn_un "max_lazy_match" rfl).trans f10,
        (hrn_un "good_match" rfl).trans f11, (hri_un "nice_match" rfl).trans f12,
        (hrn_un "insert" rfl).trans f13, (hri_un "slid" rfl).trans f14,
        (hrn_un "high_water" rfl).trans f15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin_eq.trans hwb_eq, hwcon⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨b1, b2, b3, g1, g2, g3, r1, r2, r3, r4, r5, r6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hrv 2904 _ (by decide) (by decide)).trans r1, (hrv 2920 _ (by decide) (by decide)).trans r2,
      (hrv 2928 _ (by decide) (by decide)).trans r3, (hrv 2944 _ (by decide) (by decide)).trans r4,
      (hrv 2952 _ (by decide) (by decide)).trans r5, (hrv 2968 _ (by decide) (by decide)).trans r6⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lm, dm, bm, hl, hm, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩
    exact ⟨lm, dm, bm, hl, hm,
      (hrv 2912 _ (by decide) (by decide)).trans r1, (hrv 2936 _ (by decide) (by decide)).trans r2,
      (hrv 2960 _ (by decide) (by decide)).trans r3,
      (hri_un "heap_len" rfl).trans r4,
      (hri_un "heap_max" rfl).trans r5, c1, c2, c3, c4⟩
  · intro i hi; rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (hrv (2976 + 2 * i) _ (by omega) (by omega)).trans hb⟩
  · intro i hi; rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (hrv (5308 + i) _ (by omega) (by omega)).trans hb⟩
  · intro level matches_ wsize hsize strstart insert hl hm hws hhs hss hins
    rw [hri_un "level" rfl] at hl; rw [hrn_un "matches" rfl] at hm
    rw [hrn_un "w_size" rfl] at hws; rw [hrn_un "insert" rfl] at hins
    rw [hrn_un "hash_size" rfl] at hhs; rw [hrn_un "strstart" rfl] at hss
    rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 level matches_ wsize hsize strstart insert
      hl hm hws hhs hss hins with ⟨c2, c3⟩
    exact ⟨fun h => ValidPrevChain.congr_blocks hhead_eq hprev_eq (c2 h),
      fun h => SlidOnceValid.congr_blocks hhead_eq hprev_eq (c3 h)⟩
  · rcases hbase with ⟨hbi, hgz, hmatch⟩
    refine ⟨?_, ?_, ?_⟩
    · intro st bv h1 h2; rw [hri_un "status" rfl] at h1; rw [hri_un "bi_valid" rfl] at h2; exact hbi st bv h1 h2
    · intro hn st h1; rw [hrf_un "gzhead" rfl] at hn; rw [hri_un "status" rfl] at h1; exact hgz hn st h1
    · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
      rw [hrn_un "match_length" rfl] at f1; rw [hri_un "match_available" rfl] at f2
      rw [hrn_un "lookahead" rfl] at f3; rw [hri_un "level" rfl] at f4
      rw [hri_un "strategy" rfl] at f5; rw [hri_un "last_flush" rfl] at f6
      rw [hri_un "block_start" rfl] at f7; rw [hrn_un "strstart" rfl] at f8
      rw [hrn_un "insert" rfl] at f9
      exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    rw [hri_un "level" rfl] at f1; rw [hrn_un "matches" rfl] at f2
    rw [hrn_un "hash_size" rfl] at f3; rw [hrn_un "w_size" rfl] at f4
    rw [hrn_un "strstart" rfl] at f5; rw [hrn_un "insert" rfl] at f6
    obtain ⟨hh1, hh2⟩ := hstrict lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi => ?_, fun ha => (hh2 ha).congr_blocks hhead_eq hprev_eq⟩
    obtain ⟨hv, hrv', hlt⟩ := hh1 ho i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hrv', hlt⟩
  · intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hrn_un "lookahead" rfl] at f1; rw [hri_un "level" rfl] at f2
    rw [hri_un "last_flush" rfl] at f3; rw [hri_un "block_start" rfl] at f4
    rw [hrn_un "strstart" rfl] at f5
    exact hidle lk lv lf bs ss f1 f2 f3 f4 f5

/-- Corrected precondition for `flush_pending`: `FlushPendingPre` plus the `_tr_flush_bits`
requirement `8 ≤ bi_valid → sym_next = 0` (not implied by `DeflateStateInv`). -/
def FlushPendingPre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff dw nextOut availOut,
    args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    (availOut = 0 ∨ (Writable m nextOut availOut ∧
      DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
    (∀ bv, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      8 ≤ bv → readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)

theorem FlushPendingPre2.toPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : FlushPendingPre2 prog gEnv m0 os0 m os args) : FlushPendingPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, sb, soff, dw, nextOut, availOut, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
  exact ⟨hlib, strmPtr, sb, soff, dw, nextOut, availOut, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem readNatField?_of_readIntField?_nonneg {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String}
    {v : Int} (h : readIntField? tags m p st fld = some v) (hv : 0 ≤ v) :
    readNatField? tags m p st fld = some v.toNat := by
  unfold readIntField? at h; unfold readNatField?
  cases hr : readField? tags m p st fld with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr] at h
    match x, h with
    | .int k bv, h =>
      simp only [bind, Option.bind, Option.some.injEq] at h ⊢
      subst h
      have hc := BitVec.toInt_eq_toNat_cond bv
      cases hk : k.signed
      · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq]
        split at hc <;> omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv]
    | .void, h | .undef, h | .ptr _ _, h | .null, h | .fnPtr _, h | .vaList _, h =>
      simp [bind, Option.bind] at h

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

private theorem lt_pow64_dr {a : Nat} (ha : a < 2 ^ 32) : a < 2 ^ 64 := by omega

private theorem u64_mod_dr (a : Nat) (ha : a < 2 ^ 32) :
    @BitVec.toNat IntKind.u64.bits (BitVec.ofNat 64 a) % 2 ^ IntKind.u64.bits = a := by
  simp only [IntKind.bits]; rw [BitVec.toNat_ofNat]; omega

private theorem cast_u32_dr (a : Nat) (ha : a < 2 ^ IntKind.u32.bits) :
    BitVec.ofInt 32 ((a : Int) % 4294967296) = BitVec.ofNat 32 a := by
  have h1 : a < 4294967296 := ha
  have : ((a : Int) % 4294967296) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this, BitVec.ofInt_natCast]

private theorem cast_u32_64_dr (a : Nat) (ha : a < 2 ^ 32) :
    BitVec.ofInt 32 ((a : Int) % 18446744073709551616) = BitVec.ofNat 32 a := by
  have : ((a : Int) % 18446744073709551616) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this, BitVec.ofInt_natCast]

private theorem ofNat32_toNat_dr (a : Nat) (ha : a < 2 ^ IntKind.u32.bits) : (BitVec.ofNat 32 a).toNat = a := by
  have : a < 4294967296 := ha
  rw [BitVec.toNat_ofNat]; omega

private theorem u64_rt_dr (a : Nat) (ha : a < 2 ^ IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat 64 a).toNat : Int)).toNat = a := by
  have : a < 4294967296 := ha
  simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega

private theorem u32to64_rt_dr (b : Nat) (hb : b < 2 ^ IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat IntKind.u32.bits b).toNat : Int)).toNat = b := by
  have : b < 4294967296 := hb
  simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega

def flushPendingAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_flush_pending.body

theorem flushPendingAnn_erase :
    flushPendingAnn.erase = deflateTU_fn_flush_pending.body :=
  erase_annotateCStmt {} deflateTU_fn_flush_pending.body

noncomputable def flushPendingSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)))
    (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).spec

def flushPendingRegs (sb : BlockId) (soff : Int64) (stBid : BlockId) (lenV : Val) : RegEnv :=
  [("s", Val.ptr stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("len", lenV, CTy.int IntKind.u32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

def flushPendingTail : List AnnStmt :=
  [AnnStmt.expr
     ((CExpr.var "memcpy").call
       [(CExpr.var "strm").arrow "next_out", (CExpr.var "s").arrow "pending_out", CExpr.var "len"]),
   AnnStmt.expr (CExpr.assign AssignOp.addEq ((CExpr.var "strm").arrow "next_out") (CExpr.var "len")),
   AnnStmt.expr (CExpr.assign AssignOp.addEq ((CExpr.var "s").arrow "pending_out") (CExpr.var "len")),
   AnnStmt.expr (CExpr.assign AssignOp.addEq ((CExpr.var "strm").arrow "total_out") (CExpr.var "len")),
   AnnStmt.expr (CExpr.assign AssignOp.subEq ((CExpr.var "strm").arrow "avail_out") (CExpr.var "len")),
   AnnStmt.expr (CExpr.assign AssignOp.subEq ((CExpr.var "s").arrow "pending") (CExpr.var "len")),
   AnnStmt.ifStmt (CExpr.binary BinOp.eq ((CExpr.var "s").arrow "pending") (CExpr.lit 0))
     (AnnStmt.block
       [AnnStmt.expr
           (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "pending_out") ((CExpr.var "s").arrow "pending_buf"))])
     none]

def flushPendingRest : List AnnStmt :=
  AnnStmt.ifStmt (CExpr.binary BinOp.eq (CExpr.var "len") (CExpr.lit 0)) (AnnStmt.returnStmt none) none ::
    flushPendingTail

theorem pendingOut_zero_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {dw : DeflateWitness} {pend : Nat}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw)
    (hp : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend) (h0 : pend = 0) :
    readField? tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hpd : pd = pend := Option.some.inj (r5.symm.trans hp)
  rw [r4, k9 (by omega)]; rfl

theorem flushPending_zero_post {prog : Prog} {gEnv : Env} {m0 m m1 : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {nextOut : Val}
    {availOut pend pend' bv bv' : Nat} {mb0 : BlockId → Prop}
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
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
    FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] .void m1 os := by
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
    rfl, hinv, r_no, r_ao, hp0, hbv0, heff, ?_⟩
  · dsimp only
    rw [hlen0']
    refine ⟨by omega, by rw [hp_eq]; omega, fun hz => pendingOut_zero_of_inv hinv1 hp1 hz,
      fun _ => rfl, fun hpos => absurd hpos (by omega),
      PreservesOutsideRange.of_blocks_eq hsb1, ?_, ?_, hnhl1⟩
    · exact ⟨fun b hs hna => hfp1.1 b hs (fun hm => hna (Or.inr (hm.elim Or.inl (fun h => Or.inr (Or.inl h))))),
        fun b blk h0 h1 hna => hfp1.2 b blk h0 h1
          (fun hm => hna (Or.inr (hm.elim Or.inl (fun h => Or.inr (Or.inl h)))))⟩
    · exact ⟨hspp1.1, fun b blk hb hk => ⟨fun _ => (hspp1.2 b blk hb hk).1 id, (hspp1.2 b blk hb hk).2⟩⟩
  · dsimp only
    intro b hb
    rcases hb with ht | hm
    · exact absurd ht (touchesBlock_nil b)
    · exact Or.inr (hm.elim Or.inl (fun h => Or.inr (Or.inl h)))

/-- Remaining obligation of `flush_pending` (statements after `if (len == 0) return;` when `len > 0`). -/
def FlushPendingPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m1 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (lenBv : BitVec 32)
    (k : ContPost) (nextOut : Val) (availOut pend pend' bv bv' to0 : Nat) (mb0 : BlockId → Prop)
    (vals1 vals2 : FieldVals),
    (LibGlobalsOk prog gEnv m0 os0 m1 os) →
    (DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) →
    (DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw) →
    (sb ∉ dw.ownedList) →
    (m1.blocks sb = m.blocks sb) →
    (readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut) →
    (readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut) →
    (readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to0) →
    (availOut = 0 ∨ (Writable m nextOut availOut ∧ DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb))) →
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
    (∀ m', FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] .void m' os → k.normal { regs := flushPendingRegs sb soff dw.stBid (.int .u32 lenBv), stack := [], mem := m', os := os }) →
    vcStmtListGen true prog zlibPointerConfig (flushPendingSpecs h userExt).toContracts gEnv CTy.void k
      { regs := flushPendingRegs sb soff dw.stBid (.int .u32 lenBv), stack := [], mem := m1, os := os }
      flushPendingTail

theorem flushPending_rest_vc {prog : Prog} {gEnv : Env} {m0 m m1 : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {lenBv : BitVec 32} {k : ContPost}
    {nextOut : Val} {availOut pend pend' bv bv' to0 : Nat} {mb0 : BlockId → Prop} {vals1 vals2 : FieldVals}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (hsb : sb ∉ dw.ownedList)
    (hsb1 : m1.blocks sb = m.blocks sb)
    (r_no : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut)
    (r_ao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut)
    (r_to : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to0)
    (hout_or : availOut = 0 ∨ (Writable m nextOut availOut ∧
      DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb)))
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
    (hpos : FlushPendingPosObl h userExt)
    (hk_ret : ∀ m', FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] .void m' os →
      k.onReturn .void m' os)
    (hk_norm : ∀ m', FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] .void m' os →
      k.normal { regs := flushPendingRegs sb soff dw.stBid (.int .u32 lenBv), stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig (flushPendingSpecs h userExt).toContracts gEnv CTy.void k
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
    exact hk_ret m1 (flushPending_zero_post hlib1 hinv hinv1 hsb1 r_no r_ao hp0 hp1 hbv0 hbv1 hbv_eq hp_eq
      hbb_un hun1 hfp1 hspp1 hnhl1 heff1 (by omega))
  · have hcmp0 : Sem.cmpOrd .eq
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 lenBv)))
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)))) = false := by
      rw [hA, hB]; simp [Sem.cmpOrd, hlen0]
    unfold vcBranch vcTruthy; simp only [hcmp0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    exact hpos m m1 os sb soff dw lenBv k nextOut availOut pend pend' bv bv' to0 mb0 vals1 vals2
      hlib1 hinv hinv1 hsb hsb1 r_no r_ao r_to hout_or hp0 hp1 hbv0 hbv1 hbv_eq hp_eq hbb_un hun1 hfp1 hspp1 hnhl1 heff1 hs1 hd1 hv1_no hv1_ao hv1_to hv2_pd hao_lt hpend'_lt hbv'_lt hlen (Nat.pos_of_ne_zero hlen0) hk_norm

theorem flushPending_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hpos : FlushPendingPosObl h userExt) :
    vcFn prog zlibPointerConfig (flushPendingSpecs h userExt)
      deflateTU_fn_flush_pending flushPendingAnn
      (FlushPendingPre2 prog gEnv m0 os0)
      (FrozenFlushPendingPost prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, sb, soff, dw, nextOut, availOut, rfl, rfl, htc, hinv,
    ⟨to0, r_to⟩, hsb, r_no, r_ao, hout_or, hsym8⟩
  dsimp only [deflateTU_fn_flush_pending, flushPendingAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_flush_pending, List.nil_append, h.globalEnv_eq]
  let ftb := Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt
  let fmemcpy := memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
  have hsym_tb : ftb.spec.sym = "_tr_flush_bits" := ftb.sym_eq
  have hctr_tb : (flushPendingSpecs h userExt).toContracts "_tr_flush_bits" = some ftb.spec.toCallContract := by
    dsimp only [flushPendingSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_tb, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_mc : (flushPendingSpecs h userExt).toContracts "memcpy" = some fmemcpy.toCallContract := by
    dsimp only [flushPendingSpecs]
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
  rcases hpo_tb with ⟨⟨_, rfl, hlib1, sPtr', strmPtr', dw', pend, pend', bv, bv', harg', hsp', hcore0, hinv1,
    hp0, hp1, hbv0, hbv1, hbv_eq, hp_eq, hbb_un1, hun1, hfp1, hspp1, hnhl1⟩, _, _, _, _, heff1⟩
  subst hsp'
  have hst_eq : dw.stBid = dw'.stBid := by
    injection harg' with e; injection e with e1
  have hdw : dw = dw' := DeflateWitness.unique_of_alloc hst_eq hinv.1.toAllocInv hcore0.toAllocInv
  subst hdw
  have hstrm' : strmPtr' = .ptr sb soff :=
    Option.some.inj (hcore0.2.2.2.2.2.2.2.1.symm.trans hinv.1.2.2.2.2.2.2.2.1)
  subst hstrm'
  have hpend_eq : pend0 = pend := Option.some.inj (r_pend.symm.trans hp0)
  subst hpend_eq
  have hbv_eq' : bv0.toNat = bv := Option.some.inj (r_bv.symm.trans hbv0)
  subst hbv_eq'
  have hsb_some : (m.blocks sb).isSome = true := Zlib.Proof.TreesCore.DeflateStateInvCore.strm_blk_some h hinv.1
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
  have hd1 := (Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hinv1.1).withField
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
  simp only [u32to64_rt_dr availOut hao_lt]
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  rw [u64_mod_dr pend' hpend'_lt]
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
          exact congrArg (Val.int IntKind.u32) (cast_u32_dr availOut hao_lt)) ?_
    refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
    subst hbv'
    refine flushPending_rest_vc h userExt hlib1 hinv hinv1 hsb hsb1 r_no r_ao r_to hout_or hp0 hp1 hbv0 hbv1
      hbv_eq hp_eq hbb_un1 hun1 hfp1 hspp1 hnhl1 heff1 hs1 hd1 (by vc_field_vals_tac) (by vc_field_vals_tac)
      (by vc_field_vals_tac) (by vc_field_vals_tac) hao_lt hpend'_lt hbv_lt8 (by show (BitVec.ofNat 32 availOut).toNat = _; rw [ofNat32_toNat_dr availOut hao_lt]; exact (Nat.min_eq_right (Nat.le_of_lt hgt)).symm) hpos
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
          exact congrArg (Val.int IntKind.u32) (cast_u32_64_dr pend' hpend'_lt)) ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, Sem.assignOpToBin?]
    simp only [string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits pend'))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
          exact congrArg (Val.int IntKind.u32) (cast_u32_dr pend' hpend'_lt)) ?_
    refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
    subst hbv'
    refine flushPending_rest_vc h userExt hlib1 hinv hinv1 hsb hsb1 r_no r_ao r_to hout_or hp0 hp1 hbv0 hbv1
      hbv_eq hp_eq hbb_un1 hun1 hfp1 hspp1 hnhl1 heff1 hs1 hd1 (by vc_field_vals_tac) (by vc_field_vals_tac)
      (by vc_field_vals_tac) (by vc_field_vals_tac) hao_lt hpend'_lt hbv_lt8 (by show (BitVec.ofNat 32 pend').toNat = _; rw [ofNat32_toNat_dr pend' hpend'_lt]; exact (Nat.min_eq_left (Nat.le_of_not_lt hgt)).symm) hpos
      (fun m' hpo => hpo) (fun m' hpo => ?_)
    dsimp only [SymState.exitBlock, SymState.exitFn, flushPendingRegs]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil, List.length]
    exact hpo

end Zlib.Proof
