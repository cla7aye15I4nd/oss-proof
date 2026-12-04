import Zlib.Proof.Deflate.Stored.Body.B7
import Zlib.Proof.Deflate.Stored.InvBs

/-!
# `deflate_stored` segment 2b-viii: the invariant after statement 17 (`Zlib.Proof.DeflateStoredBodyB8`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Local copy of `readVal_eq_of_memMutRange_disjoint_ib` (`InfbackEnv`, not imported). -/
theorem ds_readVal_memMut {tags : TypeEnv} {m m' : Mem}
    {b : BlockId} {lo hi : Nat} {blk : Block} {pOff : Int64} {ty : CTy}
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk)
    (hp0 : 0 ≤ pOff.toInt) (hp_sz : pOff.toInt.toNat + sizeofTy tags ty ≤ blk.size)
    (hdisj : hi ≤ pOff.toInt.toNat ∨ pOff.toInt.toNat + sizeofTy tags ty ≤ lo) :
    Sem.readVal tags m' b pOff ty = Sem.readVal tags m b pOff ty := by
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hb
  have hrb : ∀ len, len ≤ sizeofTy tags ty → m'.readBytes b pOff len = m.readBytes b pOff len := by
    intro len hlen
    have hin : Mem.inBounds blk pOff len = true := inBounds_iff.mpr ⟨hp0, by omega⟩
    have hin' : Mem.inBounds blk' pOff len = true := by simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some; apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes (pOff.toInt.toNat + i) (by omega)
  have hal_eq : ∀ al, Mem.isAligned blk' pOff al = Mem.isAligned blk pOff al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  cases hu : ty.unqual with
  | «int» k =>
    have hsz : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | ptr _ =>
    have hsz : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | array _ _ => rfl
  | enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hsz : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_enum_intKind _ _ _).symm
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | fnPtr _ _ _ =>
    have hsz : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | bitField base w sh =>
    have hsz : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [CTy.intKind?, bind, Option.bind]
    simp only [hrb _ hsz]
  | vaList =>
    have hsz : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]; rw [hrb 24 hsz]
  | bool =>
    have hsz : 1 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hsz]
  | flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hsz : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb, hb', hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hsz]
  | «void» | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
  | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl


theorem ds_bs_val (bks : Int) (lft : BitVec IntKind.u32.bits) (h0 : 0 ≤ bks) (h1 : bks < 2 ^ 62) :
    (BitVec.ofInt IntKind.i64.bits (valIntNum .i64
      (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks)) +
        BitVec.ofInt IntKind.i64.bits (valIntNum .u32 lft)))).toInt = bks + lft.toNat := by
  have hl : lft.toNat < 4294967296 := lft.isLt
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks) = bks :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  have e2 : valIntNum .u32 lft = (lft.toNat : Int) := rfl
  rw [e1, e2, ← BitVec.ofInt_add]
  have e3 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (bks + (lft.toNat : Int))) = bks + lft.toNat :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  rw [e3]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)

/-- After statement 17: `DeflateStateInv` with the new `block_start = old + left`. -/
theorem ds_post17_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {s4 s5 : SymState}
    (hpf : DsPostFlush prog gEnv m0 os0 s4) (hcw : DsCopyWin prog s4 s5) :
    ∃ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (ss : Nat) (bks : Int),
      s4.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) ∧
      readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      DeflateStateInv prog.tags gEnv s4.mem (.ptr sb soff) dw ∧
      readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      DeflateStateInv prog.tags gEnv s5.mem (.ptr sb soff) dw ∧
      readNatField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "block_start" = some bks ∧
      0 ≤ bks ∧ bks ≤ ss := by
  obtain ⟨dw, sb, soff, lftA, lenA, hv, ss, bks, nO, aO, hsr4, hleft4, hlen4, _, hL, _, _, hstrm4, hinv4, _,
    hsbo, hss4, hbks4, hno4, hao4, _, hdis4, hbks0, _, _, _, _, hlvl4, hlf4⟩ := hpf
  obtain ⟨lft0, hleft, hcase⟩ := hcw
  have e0 : lft0 = lftA := by
    have := hleft.symm.trans hleft4
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at this
    exact this
  subst e0
  rcases hcase with ⟨_, rfl⟩ | ⟨hnz, lft, len, m_mc, ob, winBid, sb', stBid', ooff, soff', bks', aO', to_, cvA, cvT,
      cvB, hlen, hsr', hstrm', hwin', hno', hbks', hao', hmin, _, _, _, hmc, _, _, _, sh, ⟨m3, h3, hmut⟩, _, hB⟩
  · rcases hinv4.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hpos⟩
    rcases hpos with ⟨p1, _, _, _, p5, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, c5, _⟩
    have e1 := Option.some.inj (q1.symm.trans hbks4)
    have e5 := Option.some.inj (q5.symm.trans hss4)
    subst e1 e5
    exact ⟨dw, sb, soff, _, _, hsr4, hstrm4, hinv4, hstrm4, hinv4, hss4, hbks4, hbks0, by omega⟩
  -- pin the witnesses
  have est : stBid' = dw.stBid := by
    have := hsr'.symm.trans hsr4
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  subst est
  have esb := Option.some.inj (hstrm'.symm.trans hstrm4)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨esb1, esb2⟩ := esb
  subst sb' soff'
  have ebk := Option.some.inj (hbks'.symm.trans hbks4)
  subst ebk
  have eno := Option.some.inj (hno4.symm.trans hno')
  subst eno
  have hob := hdis4 ob rfl
  have hnd := hinv4.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb' hob
  -- memcpy frame
  obtain ⟨bd, bs, od, os_, nn, hargs_mc, _, _, _, hother, _⟩ := hmc
  injection hargs_mc with e0 _; injection e0 with e_bd _
  subst ob
  have hfr : ∀ x, x ≠ dw.stBid → x ≠ sb → x ≠ bd → s5.mem.blocks x = s4.mem.blocks x := fun x h1 h2 h3' =>
    (hmut.2.1 x h1).trans ((h3 x h2).trans (hother x h3'))
  have hst3 : m3.blocks dw.stBid = s4.mem.blocks dw.stBid :=
    (h3 _ (fun e => hsb'.1 e.symm)).trans (hother _ (fun e => hob.1.1 e.symm))
  have hsb_mc : m_mc.blocks sb = s4.mem.blocks sb := hother sb (fun e => hob.2 e.symm)
  have hst_mc : m_mc.blocks dw.stBid = s4.mem.blocks dw.stBid := hother _ (fun e => hob.1.1 e.symm)
  obtain ⟨sblk, hsblk, hsk, hsp, hssz, hsal⟩ := hinv4.1.2.1
  obtain ⟨sblk', hsblk', hmeta, _⟩ := hmut.2.2 sblk (hst3.trans hsblk)
  have hcs := internalStateSchemaComplete_of_init h
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hss32, _⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss4
  rcases hinv4.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hpos⟩
  rcases hpos with ⟨p1, _, _, _, p5, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, c5, c6, _⟩
  have e1 := Option.some.inj (q1.symm.trans hbks4)
  have e5 := Option.some.inj (q5.symm.trans hss4)
  subst e1 e5
  -- `block_start` value
  have hbs5 : readIntField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "block_start" =
      some (p1 + lft.toNat) := by
    have hrf := sh.s2.readField?_eq rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    unfold readIntField?
    rw [hrf, hB]
    simp only [bind, Option.bind]
    exact congrArg some (ds_bs_val p1 lft hbks0 (by omega))
  have hrf : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (sh.readField?_unchanged2 hcs rfl (by simp [hf])).trans (readField?_congr_block _ hst_mc)
  have hzs5 : ∀ fld, fld ∈ (["state", "zalloc", "zfree", "opaque", "adler"] : List String) →
      readField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" fld := by
    intro fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      exact (sh.readField?_unchanged1_of_field rfl (by deflate_schema_field_tac) (by decide)).trans
        (readField?_congr_block _ hsb_mc)
  have hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy prog.tags ty ≤ 5968 →
      Sem.readVal prog.tags s5.mem dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags s4.mem dw.stBid (Int64.ofNat off) ty := by
    intro off h1 h2 ty hsz
    have hto := int64_ofNat_toInt_dw (n := off) (by omega)
    rw [ds_readVal_memMut hmut (hst3.trans hsblk) (by rw [hto]; omega) (by rw [hto, Int.toNat_natCast]; omega)
      (Or.inl (by rw [hto, Int.toNat_natCast]; omega))]
    exact readVal_eq_of_blocks_eq _ hst3 _ _
  have hinv5 := ds_inv_setBlockStart0 hinv4 hzs5
    (hfr _ (fun e => hnd.1.1 e.symm) (fun e => hsb'.2.1 e.symm) (fun e => hob.1.2.1 e.symm))
    (hfr _ (fun e => hnd.1.2.1 e.symm) (fun e => hsb'.2.2.1 e.symm) (fun e => hob.1.2.2.1 e.symm))
    (hfr _ (fun e => hnd.1.2.2.1 e.symm) (fun e => hsb'.2.2.2.1 e.symm) (fun e => hob.1.2.2.2.1 e.symm))
    (hfr _ (fun e => hnd.1.2.2.2 e.symm) (fun e => hsb'.2.2.2.2 e.symm) (fun e => hob.1.2.2.2.2 e.symm))
    ⟨sblk', hsblk', hmeta.2.2.2.1.trans hsk, hmeta.2.2.1.trans hsp, by rw [hmeta.1]; exact hssz,
      by rw [hmeta.2.1]; exact hsal⟩
    hrf hrv hss4 hbs5 (by omega) (by omega) (by omega) hlvl4 rfl hlf4
  exact ⟨dw, sb, soff, p5, p1 + lft.toNat, hsr4, hstrm4, hinv4, (hrf "strm" (by decide)).trans hstrm4, hinv5,
    by unfold readNatField?; rw [hrf "strstart" (by decide)]; exact hss4, hbs5, by omega, by omega⟩

end Zlib.Proof
