import Zlib.Proof.Deflate.Blocks.Fast.Match
import Zlib.Proof.Deflate.Blocks.Fast.Ins

/-!
# `deflate_fast` match arm: the `max_insert_length` insert loop (`Zlib.Proof.DeflateBlocksFastInsLoop`)

`match_length--; do { strstart++; INSERT_STRING(s, strstart, hash_head); } while (--match_length != 0);
strstart++;` with a concrete loop annotation (`dbP3_insInv` / `dbP3_insMeas`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- The loop body `{ strstart++; INSERT_STRING }`. -/
def dbP3_body : AnnStmt :=
  .block [.expr (.incDec .postInc ((CExpr.var "s").arrow "strstart")), .expr fastInsExpr]

/-- The loop condition `--s->match_length != 0`. -/
def dbP3_cond : CExpr := .binary .ne (.incDec .preDec ((CExpr.var "s").arrow "match_length")) (.lit 0)

theorem dbP3_fastMLoop_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastMLoop prog gEnv m0 os0 insInv insMeas =
      .block [.expr (.incDec .postDec ((CExpr.var "s").arrow "match_length")),
        .doWhileLoop dbP3_body dbP3_cond insInv insMeas,
        .expr (.incDec .postInc ((CExpr.var "s").arrow "strstart"))] := rfl

/-- `--s->fld` in R-position on a `uInt` state field. -/
theorem dbP3_vcR_preDec_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {oldV : BitVec IntKind.u32.bits} {fld : String} {off : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 oldV))
    (hpos : 1 ≤ oldV.toNat)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits (oldV.toNat - 1))) →
      K (.int .u32 (BitVec.ofNat IntKind.u32.bits (oldV.toNat - 1))) (.typedef "uInt" (.int .u32))
        { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprR prog cfg contracts baseEnv s [] [] (.incDec .preDec (.arrow (.var "s") fld)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcIncDecPlaceFinish
  rw [i64_ofInt_zero_add_bl, hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd' : Sem.readVal prog.tags m stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 oldV) := by
    simpa [Sem.readVal, CTy.unqual] using hrd
  rw [hrd']; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hid : BitVec.ofInt IntKind.u32.bits (oldV.toNat : Int) = oldV := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : oldV + BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (oldV.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt).toNat = 4294967295 := rfl
    have hlt : oldV.toNat < 4294967296 := oldV.isLt
    have h2 : (2 : Nat) ^ IntKind.u32.bits = 4294967296 := rfl
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, h2]; omega
  rw [hid, hsub]
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (BitVec.ofNat IntKind.u32.bits (oldV.toNat - 1)) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

/-- The loop condition: `--match_length` then `!= 0`. -/
theorem dbP3_cond_vc
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {j : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "match_length" =
      some (160, .typedef "uInt" (.int .u32)))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j)))
    (hj1 : 1 ≤ j) (hj32 : j < 2 ^ 32)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 160) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 (j - 1))) →
      ∀ t, K (.int .i32 (if (j - 1 ≠ 0) then 1 else 0)) t { s with mem := m' } [] [(stBid, Int64.ofNat 160, 4)]) :
    vcExprR prog cfg contracts baseEnv s [] [] dbP3_cond K := by
  have hjt : (BitVec.ofNat 32 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32]
  unfold dbP3_cond
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_binary_mk]
  refine dbP3_vcR_preDec_u32 hlook hfl (by decide) (by decide) hsb hsrw hssz hsba hrd (by erw [hjt]; omega)
    (fun m' hbm hrd' => ?_)
  erw [hjt] at hrd' ⊢
  dsimp only
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  have e : valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits (j - 1)) = ((j - 1 : Nat) : Int) := by
    show ((BitVec.ofNat 32 (j - 1)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e0 : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := by
    decide
  rw [e, e0]
  have e2 : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits ((j - 1 : Nat) : Int)) = ((j - 1 : Nat) : Int) := by
    show ((BitVec.ofInt 32 ((j - 1 : Nat) : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  try rw [e2]
  have hk' := hk m' hbm hrd' (CTy.int IntKind.i32)
  by_cases hz : j - 1 = 0
  · have hc : Sem.cmpOrd .ne ((j - 1 : Nat) : Int) 0 = false := by simp [Sem.cmpOrd, hz]
    simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte] at hk'
    rw [hc]; simpa using hk'
  · have hc : Sem.cmpOrd .ne ((j - 1 : Nat) : Int) 0 = true := by simp [Sem.cmpOrd]; omega
    simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte] at hk'
    rw [hc]; simpa using hk'

/-- `INSERT_STRING` as a bare expression statement (the insert-loop body's second statement). -/
theorem dbP3_insert_expr_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid wb pb hb : BlockId} {wblk sblk pblk hblk : Block}
    {ih hsh ss hm wm : Nat} {vhh : Val}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : r.lookup "hash_head" = some (vhh, ipTy))
    (r_ih : readField? prog.tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 ih)))
    (r_sh : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_shift" =
      some (.int .u32 (BitVec.ofNat 32 hsh))) (hsh16 : hsh ≤ 16)
    (r_win : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_hm : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 hm))) (hm32 : hm < 2 ^ 32)
    (r_wm : readField? prog.tags m (.ptr stBid 0) "internal_state" "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)))
    (r_pv : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0))
    (r_hd : readField? prog.tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hss : ss + 3 < 65536) (hwm : wm < 2 ^ 32)
    (hwb : m.blocks wb = some wblk) (hsz : ss + 3 ≤ wblk.size) (hu : ∃ u : UInt8, wblk.bytes (ss + 2) = .byte u)
    (hsb : m.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : m.blocks pb = some pblk) (hpp : pblk.perm = .rw) (hpsz : 2 * wm + 2 ≤ pblk.size)
    (hpev : pblk.baseAddr.toNat % 2 = 0)
    (hhb : m.blocks hb = some hblk) (hhp : hblk.perm = .rw) (hhsz : 2 * hm + 2 ≤ hblk.size)
    (hhev : hblk.baseAddr.toNat % 2 = 0)
    (hhd_rd : ∀ i ≤ hm, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv))
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb) (hne_ph : pb ≠ hb)
    (hk : ∀ (W : BitVec 32) (I : Nat) (oldHv : BitVec 16) (m1 m2 m3 : Mem) (blkP blkH : Block),
      W.toNat ≤ hm → BlkMut m m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4) →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) →
      Sem.readVal prog.tags m hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) →
      I = ss &&& wm → m2.blocks pb = some blkP →
      BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv) →
      MemMutRange m1 m2 pb (2 * I) (2 * I + 2) →
      Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * I)) (.int .u16) = some (.int .u16 oldHv) →
      (∀ j, j ≠ I → 2 * j + 2 ≤ pblk.size →
        Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m1 pb (Int64.ofNat (2 * j)) (.int .u16)) →
      m3.blocks hb = some blkH →
      BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 ss)) →
      MemMutRange m2 m3 hb (2 * W.toNat) (2 * W.toNat + 2) →
      Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 ss)) →
      (∀ j, j ≠ W.toNat → 2 * j + 2 ≤ hblk.size →
        Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m2 hb (Int64.ofNat (2 * j)) (.int .u16)) →
      K.normal (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m3 os)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K { regs := r, stack := [], mem := m, os := os }
      (.expr fastInsExpr) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rw [vcStmtGen_expr_mk]
  refine fast_ins_vc h hs_r r_ih r_sh hsh16 r_win r_ss r_hm hm32 (by omega) hwb hsz hu hsb hsrw hssz hsba
    (fun W m1 hW hbm hrd => ?_)
  have hun : ∀ fld, fld ≠ "ins_h" → readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr stBid 0) "internal_state" fld := fun fld hf =>
    hbm.readField?_unchanged hok hcs hsb (insh_field_untouched hf)
  have hWlt : W.toNat < 2 ^ 32 := W.isLt
  have hihN := readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
    (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
    (show Sem.readVal prog.tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 W.toNat)) by
      rw [hrd, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hWlt
  obtain ⟨_, r_ih1⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hihN
  have hhb1 : m1.blocks hb = some hblk := (hbm.otherEq _ (Ne.symm hne_sh)).trans hhb
  have hpb1 : m1.blocks pb = some pblk := (hbm.otherEq _ (Ne.symm hne_sp)).trans hpb
  obtain ⟨oldHv, hold⟩ := hhd_rd W.toNat hW
  have hold1 : Sem.readVal prog.tags m1 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) := by
    rw [readVal_eq_of_blocks_eq prog.tags (hbm.otherEq _ (Ne.symm hne_sh))]; exact hold
  refine fast_prev_vc h hs_r hhh ((hun _ (by decide)).trans r_ss) ((hun _ (by decide)).trans r_wm)
    ((hun _ (by decide)).trans r_pv) ((hun _ (by decide)).trans r_hd) r_ih1 (by omega) hwm hWlt
    hpb1 hpp hpsz hpev hhb1 (by omega) hold1 (fun I m2 blkP hI hpb2 hbwP hmmP hrdP hothP mv mh => ?_)
  have hst2 : ∀ fld, readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld := fun fld =>
    readField?_congr_block _ (hmmP.2.1 _ hne_sp)
  have hhb2 : m2.blocks hb = some hblk := (hmmP.2.1 _ (Ne.symm hne_ph)).trans hhb1
  refine fast_headw_vc h (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hs_r)
    ((hst2 _).trans ((hun _ (by decide)).trans r_ss)) ((hst2 _).trans ((hun _ (by decide)).trans r_hd))
    ((hst2 _).trans r_ih1) (by omega) hWlt hhb2 hhp (by omega) hhev
    (fun m3 blkH hhb3 hbwH hmmH hrdH hothH mv' mh' => ?_)
  exact hk W I oldHv m1 m2 m3 blkP blkH hW hbm hrd hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH hothH


private theorem dbP3_ss_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "strstart") || decide (f.off + f.sz ≤ 172) || decide (176 ≤ f.off)) = true := by
  decide

theorem dbP3_ss_field_untouched {fld : String} (hnf : fld ≠ "strstart") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (172 ≤ fd.off + j ∧ fd.off + j < 172 + 4) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbP3_ss_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

/-- One iteration body `{ strstart++; INSERT_STRING }` from a state where `strstart = c`. -/
theorem dbP3_body_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid wb pb hb : BlockId} {wblk sblk pblk hblk : Block}
    {ih hsh c hm wm : Nat} {vhh : Val}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : r.lookup "hash_head" = some (vhh, ipTy))
    (r_ih : readField? prog.tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 ih)))
    (r_sh : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_shift" =
      some (.int .u32 (BitVec.ofNat 32 hsh))) (hsh16 : hsh ≤ 16)
    (r_win : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0))
    (hss_rd : Sem.readVal prog.tags m stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c)))
    (r_hm : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 hm))) (hm32 : hm < 2 ^ 32)
    (r_wm : readField? prog.tags m (.ptr stBid 0) "internal_state" "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)))
    (r_pv : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0))
    (r_hd : readField? prog.tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hss : c + 1 + 3 < 65536) (hwm : wm < 2 ^ 32)
    (hwb : m.blocks wb = some wblk) (hsz : c + 1 + 3 ≤ wblk.size)
    (hu : ∃ u : UInt8, wblk.bytes (c + 1 + 2) = .byte u)
    (hsb : m.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : m.blocks pb = some pblk) (hpp : pblk.perm = .rw) (hpsz : 2 * wm + 2 ≤ pblk.size)
    (hpev : pblk.baseAddr.toNat % 2 = 0)
    (hhb : m.blocks hb = some hblk) (hhp : hblk.perm = .rw) (hhsz : 2 * hm + 2 ≤ hblk.size)
    (hhev : hblk.baseAddr.toNat % 2 = 0)
    (hhd_rd : ∀ i ≤ hm, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv))
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb) (hne_ph : pb ≠ hb) (hne_sw : stBid ≠ wb)
    (hk : ∀ (ma : Mem) (W : BitVec 32) (I : Nat) (oldHv : BitVec 16) (m1 m2 m3 : Mem) (blkP blkH : Block),
      BlkMut m ma stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
      Sem.readVal prog.tags ma stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (c + 1))) →
      W.toNat ≤ hm → BlkMut ma m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4) →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) →
      Sem.readVal prog.tags ma hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) →
      I = (c + 1) &&& wm → m2.blocks pb = some blkP →
      BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv) →
      MemMutRange m1 m2 pb (2 * I) (2 * I + 2) →
      Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * I)) (.int .u16) = some (.int .u16 oldHv) →
      (∀ j, j ≠ I → 2 * j + 2 ≤ pblk.size →
        Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m1 pb (Int64.ofNat (2 * j)) (.int .u16)) →
      m3.blocks hb = some blkH →
      BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 (c + 1))) →
      MemMutRange m2 m3 hb (2 * W.toNat) (2 * W.toNat + 2) →
      Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (c + 1))) →
      (∀ j, j ≠ W.toNat → 2 * j + 2 ≤ hblk.size →
        Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m2 hb (Int64.ofNat (2 * j)) (.int .u16)) →
      K.normal (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m3 os)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K { regs := r, stack := [], mem := m, os := os }
      dbP3_body := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  unfold dbP3_body
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_postInc_u32 (fld := "strstart") (off := 172) (oldV := BitVec.ofNat 32 c) hs_r
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb hsrw hssz hsba hss_rd (fun ma hbm hrd => ?_)
  dsimp only
  have hun : ∀ fld, fld ≠ "strstart" → readField? prog.tags ma (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr stBid 0) "internal_state" fld := fun fld hf =>
    hbm.readField?_unchanged hok hcs hsb (dbP3_ss_field_untouched hf)
  have hrd' : Sem.readVal prog.tags ma stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (c + 1))) := by
    rw [hrd]; exact congrArg (fun x => some (Val.int IntKind.u32 x)) (BitVec.ofNat_add_ofNat (n := 32) c 1)
  have hssN := readNatField?_of_readVal_u32_bl hok (fld := "strstart")
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd' (by omega)
  obtain ⟨_, r_ss1⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hssN
  obtain ⟨sblkA, hsbA, hmsA, _⟩ := hbm.blkRel sblk hsb
  rw [vcStmtListGen_singleton_mk]
  refine dbP3_insert_expr_vc h hs_r hhh ((hun _ (by decide)).trans r_ih) ((hun _ (by decide)).trans r_sh) hsh16
    ((hun _ (by decide)).trans r_win) r_ss1 ((hun _ (by decide)).trans r_hm) hm32
    ((hun _ (by decide)).trans r_wm) ((hun _ (by decide)).trans r_pv) ((hun _ (by decide)).trans r_hd)
    hss hwm ((hbm.otherEq _ (Ne.symm hne_sw)).trans hwb) hsz hu hsbA (hmsA.2.2.1.trans hsrw)
    (by rw [hmsA.1]; exact hssz) (by rw [hmsA.2.2.2.2]; exact hsba)
    ((hbm.otherEq _ (Ne.symm hne_sp)).trans hpb) hpp hpsz hpev
    ((hbm.otherEq _ (Ne.symm hne_sh)).trans hhb) hhp hhsz hhev
    (fun i hi => by
      rw [readVal_eq_of_blocks_eq prog.tags (hbm.otherEq _ (Ne.symm hne_sh))]; exact hhd_rd i hi)
    hne_sp hne_sh hne_ph
    (fun W I oldHv m1 m2 m3 blkP blkH hW hbm1 hrd1 hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH hothH => ?_)
  show K.normal (SymState.exitBlock (SymState.mk _ [] m3 os) r.length 0)
  rw [SymState.exitBlock_self_bl _ (by simp) (show List.length ([] : Env) = 0 from rfl)]
  exact hk ma W I oldHv m1 m2 m3 blkP blkH hbm hrd' hW hbm1 hrd1 hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH
    hrdH hothH

/-- Concrete measure of the insert loop: the current `match_length`. -/
def dbP3_insMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "s" with
  | some (.ptr b _, _) => (readNatField? tags s.mem (.ptr b 0) "internal_state" "match_length").getD 0
  | _ => 0

end Zlib.Proof
