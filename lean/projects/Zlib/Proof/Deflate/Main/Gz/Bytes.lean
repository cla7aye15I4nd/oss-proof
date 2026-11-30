import Zlib.Proof.Deflate.Main.Gz.Null
import Zlib.Proof.Deflate.Reset.Basic

/-!
# `deflate()` gzip header bytes (`Zlib.Proof.DeflateMainGzBytes`)

`dmg_bytesOut_of_bsh`: a `BitStreamHeap` run of `k` `put_byte`s gives `DMGzBytesOut … k` (generalizes
`putShortMSB_post`). `dmGzMagic_of`: the three magic bytes `31, 139, 8` (`DMGzMagic`), proved.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl
open Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem dmg_bytesOut_of_bsh {prog : Prog} {gEnv : Env} {m0 mA mB : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {pend pbsz bv k : Nat} {biBuf : BV16} {W : List String}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlib : LibGlobalsOk prog gEnv m0 os0 mA os)
    (hinv : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hsb : sb ∉ dw.ownedList)
    (hpo : readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpend : readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hpbsz : readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hbv8 : bv < 8)
    (hsym : readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∨
      ∃ litBuf, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
        pend + k ≤ litBuf)
    (hW : ∀ w ∈ W, w = "pending")
    (sh : BitStreamHeap prog.tags mA os mB os dw.stBid dw.pbufBid pbsz pend (pend + k) biBuf bv W) :
    DMGzBytesOut prog gEnv m0 os0 mA mB os sb soff dw k := by
  have hinv' := sh.to_deflateStateInv h hinv.1 hinv.2.toRestTail hsb
    (fun w hw => by rw [hW w hw]; simp)
    hpbsz hpend (fun _ => hpo)
    (fun _ => hsym.imp id (fun ⟨lb, hlb, hle⟩ => ⟨lb, hlb, by omega⟩))
    hbv8 (fun hc => absurd (hW _ hc) (by decide))
  have hcomp := internalStateSchemaComplete_of_init h
  obtain ⟨sblk0, hsblk0, hsk0, _⟩ := hinv.1.2.1
  have hpb_heap : ∃ pb, mA.blocks dw.pbufBid = some pb ∧ pb.kind = .heap := by
    obtain ⟨pb, hpb, hpk, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
    exact ⟨pb, hpb, hpk⟩
  have hplt : pend + k < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
  have hpend'_rd : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" =
      some (pend + k) := by
    unfold readNatField?
    rw [sh.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt hplt]
  refine ⟨sh.libGlobalsOk hlib, hinv', fun p hp => ?_,
    fun fld hne => sh.readField?_unchanged hcomp hsblk0 (fun hm => hne (hW _ hm)),
    sh.eff_blocks_both, sh.framePreserved (fun b hb => hb.imp id (·.2)),
    sh.stackPostPreserved ⟨sblk0, hsblk0, hsk0⟩ hpb_heap, sh.noHeapLeak⟩
  rw [hpend] at hp; injection hp with e; subst e; exact hpend'_rd

theorem dmg_val_lit {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {s : SymState}
    {n : Int} {k : IntKind} {suf : LitSuffix} {rad : LitRadix} {sym? : Option String} {stB pbB : BlockId}
    (hne : stB ≠ pbB) :
    vcExprR prog cfg contracts baseEnv s [] [(stB, Int64.ofInt 40, 8)] (CExpr.lit n k suf rad sym?).paren
      (fun rv _ s2 _ mh2 => s2 = s ∧ (∀ p ∈ mh2, p.1 ≠ pbB) ∧ ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  cases s
  rw [vcExprR_paren_mk, vcExprR_lit_mk]
  refine ⟨rfl, fun p hp => ?_, k, _, rfl⟩
  simp only [List.mem_singleton] at hp; subst hp; exact hne

theorem dmg_bv8 {prog : Prog} {gEnv : Env} {m0 mm : Mem} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hxm : DMExtra prog gEnv m0 mm [.ptr sb soff, .int .i32 flush])
    (hinvm : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw) :
    ∃ bv, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8 := by
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
  obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
    hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt := hxm.biValid rfl hinvm r7 r8 q5 q1 r4 r13
  have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
  refine ⟨bvI.toNat, ?_, by omega⟩
  unfold readNatField?; rw [hrf]
  obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
  simp [IntKind.signed, dm_toInt_small' k (by omega)]

theorem dmGzMagic_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMGzMagic h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨⟨m7, hro7, hmut1⟩, _, hinv1, hlib1⟩ := ha
  have hinvm := hi.1.2.2.1
  have hxm := hi.1.2.2.2.1
  -- `sb ∉ ownedList`
  have hsbo : sb ∉ dw.ownedList := by
    obtain ⟨_, sp, fl, hargs, hstx⟩ := hc.1
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    have hdw0 := deflateStateInv_unique_de hinv0 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1; subst hdw0
    exact hsbo
  have hsbne : dw.stBid ≠ sb := fun e => hsbo (by rw [← e]; simp [DeflateWitness.ownedList])
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid := by
    obtain ⟨sblk, hsblk, _⟩ := hinvm.1.2.1
    have hlt : dw.stBid < mm.nextBlock := Nat.lt_of_not_le (fun hle => by rw [mm.fresh _ hle] at hsblk; cases hsblk)
    exact (hmut1.2.1 _ hsbne).trans (hro7.2.1 _ hlt)
  have hN1 : ∀ fld, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := fun _ => readNatField?_congr_block _ hS1
  have hpdm : readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 :=
    hi.2.2.1 (Or.inl hs)
  have hpd1 := (hN1 "pending").trans hpdm
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv1 := (hN1 "bi_valid").trans hbvm
  obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4', r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
    _, _, _, _, k9, _⟩ := hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have epd : pd = 0 := by rw [hpd1] at r5; exact (Option.some.inj r5).symm
  have epo : pOut = 0 := k9 epd
  subst epd epo
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    deflateCore_bitStream_setup h hinv1.1 hpd1 hbv1 r2
  have sh := BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  dsimp only [dmS, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtListGen_cons_mk]
  refine sh.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun m2 sh1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine sh1.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun m3' sh2 => ?_)
  dsimp only; rw [vcStmtListGen_singleton_mk]
  refine sh2.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun m4 sh3 => ?_)
  refine ⟨m4, dmg_bytesOut_of_bsh (k := 3) h hlib1 hinv1 hsbo (by simpa using r4') hpd1 r2 hbv8
    (Or.inr ⟨lb, r1, by omega⟩) (fun w hw => by simp at hw; omega) sh3, rfl⟩

end Zlib.Proof.DeflateMainGz
