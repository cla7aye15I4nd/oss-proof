import Zlib.Proof.Trees.Flush.Block.Static

/-!
# `_tr_flush_block`, `level > 0`: static `compress_block` precondition (`Zlib.Proof.TreesFlushBlockStaticCB`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesSend Zlib.Proof.TreesCompress Zlib.Proof.Math.Trees

/-- `compress_block(s, static_ltree, static_dtree)` after the 3-bit header, from the state at the
arm entry `m4` (`pending = 0`). -/
theorem tfb_static_cb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m4 m5 : Mem} {os : OSState} {st pbuf : BlockId} {bufPtr : Val} {storedLen : BV64} {last bvx : BV32}
    {olb slb : BV64} {pbsz pend1 bv0 bv1 lit n : Nat} {biBuf5 : BV16} {s4 pblk4 : Block}
    (sh1 : BitStreamHeap prog.tags m4 os m5 os st pbuf pbsz 0 pend1 biBuf5 bv1 ["bi_valid", "bi_buf", "pending"])
    (hlib4 : LibGlobalsOk prog gEnv m0 os0 m4 os)
    (hs4 : m4.blocks st = some s4) (hsrw : s4.perm = .rw)
    (hpbsz4 : readNatField? prog.tags m4 (.ptr st 0) "internal_state" "pending_buf_size" = some pbsz)
    (hsb4 : readField? prog.tags m4 (.ptr st 0) "internal_state" "sym_buf" = some (.ptr pbuf (Int64.ofNat lit)))
    (hlb4 : readNatField? prog.tags m4 (.ptr st 0) "internal_state" "lit_bufsize" = some lit)
    (hsn4 : readNatField? prog.tags m4 (.ptr st 0) "internal_state" "sym_next" = some (3 * n))
    (hpblk4 : m4.blocks pbuf = some pblk4) (hpp4 : pblk4.perm = .rw)
    (hby4 : ∀ j < 3 * n, ∃ u : UInt8, pblk4.bytes (lit + j) = .byte u)
    (hdist4 : ∀ k < n, symDistAt pblk4 lit k ≤ 32768)
    (hlb1 : 128 ≤ lit) (hlb2 : lit ≤ 32768) (hn : n ≤ lit - 1) (hpbsz : pbsz = 4 * lit)
    (har : 8 * pend1 + bv1 = bv0 + 3) (hbv0 : bv0 ≤ 16) (hp1 : pend1 ≤ 2) (hbv1 : bv1 ≤ 16)
    (hbu4 : ∃ bu, readIntField? prog.tags m4 (.ptr st 0) "internal_state" "bi_used" = some bu)
    (hK : ∀ m6 pend' (biBuf' : BV16) bv',
      BitStreamHeap prog.tags m4 os m6 os st pbuf pbsz 0 pend' biBuf' bv' tfbBsNames →
      (∃ bu, readIntField? prog.tags m6 (.ptr st 0) "internal_state" "bi_used" = some bu) →
      8 * pend' + bv' ≤ 8 * pbsz →
      J { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m6, os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m5, os := os }
      tfbCallS := by
  have hcomp := internalStateSchemaComplete_of_init h
  have hlib5 := sh1.libGlobalsOk hlib4
  obtain ⟨pblk5, hp5, hmeta5, hsz5, _, hold5⟩ := sh1.pbuf_post_facts hpblk4
  obtain ⟨s5, hs5, _, _, hperm5, _, _⟩ := sh1.stBlk_meta hs4
  have hprw5 : pblk5.perm = .rw := by rw [hmeta5.2.2.1]; exact hpp4
  have hby5 : ∀ j < 3 * n, pblk5.bytes (lit + j) = pblk4.bytes (lit + j) :=
    fun j _ => hold5 _ (by have := sh1.pendLe; omega)
  have hdist5 : ∀ k < n, symDistAt pblk5 lit k ≤ 32768 := by
    intro k hk
    have e : symDistAt pblk5 lit k = symDistAt pblk4 lit k := by
      unfold symDistAt
      rw [show lit + 3 * k = lit + (3 * k) from rfl, hby5 (3 * k) (by omega),
        show lit + 3 * k + 1 = lit + (3 * k + 1) by omega, hby5 (3 * k + 1) (by omega)]
    rw [e]; exact hdist4 k hk
  obtain ⟨bl, bd, hlu_l, hlu_d, hTL, hTD⟩ :=
    staticTrees_treeTableOk (activeL := fun i => 0 < symLtreeFreq pblk5 lit (3 * n / 3) i)
      (activeD := fun i => 0 < symDtreeFreq pblk5 lit (3 * n / 3) i)
      h hlib5 hs5 (by rw [hperm5, hsrw]) hp5 hprw5
  have hpb5 : readField? prog.tags m5 (.ptr st 0) "internal_state" "pending_buf" = some (.ptr pbuf 0) :=
    sh1.sAt.readField?_eq rfl fd_pending_buf (by vc_field_vals_tac)
  have hpbsz5 : readNatField? prog.tags m5 (.ptr st 0) "internal_state" "pending_buf_size" = some pbsz := by
    unfold readNatField? at hpbsz4 ⊢; rw [sh1.readField?_unchanged hcomp hs4 (by decide)]; exact hpbsz4
  have hpend5 : readNatField? prog.tags m5 (.ptr st 0) "internal_state" "pending" = some pend1 := by
    unfold readNatField?; rw [sh1.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
    dsimp only [IntKind.bits]; exact bv64_tn_ofNat (by have := sh1.pbszLt; have := sh1.pendLe; omega)
  have hbv5 : readNatField? prog.tags m5 (.ptr st 0) "internal_state" "bi_valid" = some bv1 :=
    StructAt.readNatField?_i32_of_nonneg sh1.sAt rfl fd_bi_valid (by vc_field_vals_tac)
      (by rw [bv32_ti_ofNat (by omega)]; omega) (by rw [bv32_ti_ofNat (by omega)]; omega)
  have hbb5 := StructAt.readNatField?_u16 sh1.sAt rfl fd_bi_buf (by vc_field_vals_tac) rfl
  have hsb5 : readField? prog.tags m5 (.ptr st 0) "internal_state" "sym_buf" = some (.ptr pbuf (Int64.ofNat lit)) :=
    (sh1.readField?_unchanged hcomp hs4 (by decide)).trans hsb4
  have hlb5 : readNatField? prog.tags m5 (.ptr st 0) "internal_state" "lit_bufsize" = some lit := by
    unfold readNatField? at hlb4 ⊢; rw [sh1.readField?_unchanged hcomp hs4 (by decide)]; exact hlb4
  have hsn5 : readNatField? prog.tags m5 (.ptr st 0) "internal_state" "sym_next" = some (3 * n) := by
    unfold readNatField? at hsn4 ⊢; rw [sh1.readField?_unchanged hcomp hs4 (by decide)]; exact hsn4
  have hb := static_compress_bounds (pblk := pblk5) hlb1 hpbsz hn hbv0 hdist5
  have h3n : 3 * n / 3 = n := by omega
  refine tfb_static_call h userExt J hlu_l hlu_d ⟨hlib5, st, pbuf, bl, bd, 0, 0, pbsz, lit, 3 * n, pend1, bv1,
    biBuf5.toNat, pblk5, staticLtreeLen, staticDtreeLen, rfl, sh1.hne, sh1.sAt.congr_vals (fun _ _ _ h => by cases h),
    hpb5, hpbsz5, hpend5, hbb5, hbv5, hsb5, hlb5, hsn5, hbv1, by omega, by omega, sh1.pbszLt, by omega,
    hp5, hprw5, hsz5, fun j hj => by rw [hby5 j hj]; exact hby4 j hj, fun k hk => hdist5 k (by omega),
    hTL, hTD, fun k hk => ?_, ?_⟩ (fun m6 hpost => ?_)
  · rw [symPrefixBits_eq_symCumBits]; have := hb.1 k (by omega); omega
  · rw [h3n, symPrefixBits_eq_symCumBits]; have := hb.2; omega
  · rcases hpost with ⟨_, _, _, stB, pbB, ltB, dtB, ltO, dtO, pbszP, litP, symP, pend0P, bv0P, pend', bv',
      biBuf', pblk0P, pblk', LP, DP, harg, _, _, hpbP, hpbszP, hpend0P, _, _, _, _, _, _, shP, _, _, _, _, _, _, _,
      hcapP, _, _, _, _, hrfP, _⟩
    injection harg with a1 _; injection a1 with hstB _
    subst hstB
    have hpbE : pbB = pbuf := by
      have e := hpbP.symm.trans hpb5; simp only [Option.some.injEq, Val.ptr.injEq] at e; exact e.1
    subst hpbE
    have e1 : pbszP = pbsz := Option.some.inj (hpbszP.symm.trans hpbsz5)
    subst e1
    have e2 : pend0P = pend1 := Option.some.inj (hpend0P.symm.trans hpend5)
    subst e2
    refine hK m6 pend' biBuf' bv' ((sh1.trans shP).widen_written (by decide)) ?_ hcapP
    obtain ⟨bu, hbu⟩ := hbu4
    refine ⟨bu, ?_⟩
    unfold readIntField? at hbu ⊢
    rw [hrfP "bi_used" (by decide), sh1.readField?_unchanged hcomp hs4 (by decide)]; exact hbu

end Zlib.Proof.TreesFlushBlock
