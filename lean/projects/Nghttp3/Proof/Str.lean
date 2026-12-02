import Nghttp3.Proof.Init
import VCGen.AutoCore
import VCGen.LibcSpecs

namespace Nghttp3.Proof.Str

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call
open Nghttp3.Spec Nghttp3.Str

private abbrev sizeTy := CTy.typedef "size_t" (.int .u64)

/-! ## 1. `nghttp3_cpymem` -/

private theorem evalPtrAdd_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    {el : CTy} {k : Nat}
    (hsz1 : sizeofTy tags el = 1)
    (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt) (hhi : off.toInt + (k : Int) ≤ (blk.size : Int)) :
    evalPtrAdd strict tags m (.ptr b off) el (k : Int) =
      some (.ptr b (Int64.ofInt (off.toInt + (k : Int)))) := by
  unfold evalPtrAdd strict
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hsz1, bind, Option.bind]
  have hmul : (k : Int) * max 1 ((1 : Nat) : Int) = (k : Int) := by
    change (k : Int) * 1 = (k : Int); omega
  have hlo' : 0 ≤ off.toInt + (k : Int) := by omega
  simp only [hmul, hlo', hhi, decide_true, Bool.and_self, guard_true, pure, Pure.pure]

theorem cpymem_body (prog : Prog)
    (hfn_memcpy : prog.fns "memcpy" = none)
    (hproto_memcpy : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false))
    (hlookup_memcpy : (prog.fnStatics "nghttp3_cpymem" ++ prog.globalEnv).lookup "memcpy" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none)
    (hsz1 : sizeofTy prog.tags u8Ty = 1) :
    vcFn prog strict
      (SpecEnv.insert (memcpySpec hfn_memcpy (fun _ _ _ _ => Iff.rfl))
        (SpecEnv.empty prog strict Libc.ExtStep))
      strTU_fn_nghttp3_cpymem (annotateCStmt {} strTU_fn_nghttp3_cpymem.body)
      (fun m os args => ∃ bd bs od os_ n,
        args = [.ptr bd od, .ptr bs os_, .int .u64 n] ∧
        MemcpyPre m os [.ptr bd od, .ptr bs os_, .int .u64 n])
      (fun m os args rv m' os' => ∃ bd bs od os_ n,
        args = [.ptr bd od, .ptr bs os_, .int .u64 n] ∧
        rv = .ptr bd (Int64.ofInt (od.toInt + (n.toNat : Int))) ∧
        MemcpyPost m os [.ptr bd od, .ptr bs os_, .int .u64 n] (.ptr bd od) m' os' ∧
        FramePreserved m m' (writes [.ptr bd od])) := by
  rintro m os args _ _ ⟨bd, bs, od, os_, n, rfl, hpre⟩
  have hpre_orig := hpre
  obtain ⟨bd0, bs0, od0, os0, n0, bytes, hargs0, _, hrd0, hwr0⟩ := hpre
  injection hargs0 with h1 h23
  injection h1 with hbd hod
  injection h23 with h2 h34
  injection h2 with hbs hos_
  injection h34 with h3
  injection h3 with _ hn
  subst hbd hod hbs hos_ hn
  obtain ⟨blk_d, hbd_m, _, hin_d⟩ := validWritableRange_iff.mp hwr0
  have hin_d' := inBounds_iff.mp hin_d
  generalize hspecs : SpecEnv.insert (memcpySpec hfn_memcpy (fun _ _ _ _ => Iff.rfl))
      (SpecEnv.empty prog strict Libc.ExtStep) = specs
  have hspec_memcpy : specs "memcpy" = some (memcpySpec hfn_memcpy (fun _ _ _ _ => Iff.rfl)) := by
    rw [← hspecs]
    simp [memcpySpec, CallSpec.of_ext]
  dsimp only [strTU_fn_nghttp3_cpymem, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dsimp only
  iterate 5 vc_unfold
  rw [hlookup_memcpy, henum _ (by decide), hproto_memcpy, hspec_memcpy]
  dsimp only [Option.map, memcpySpec, CallSpec.of_ext]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have hcoerce : coerceCallArgs m [CTy.void.ptr, CTy.void.const_.ptr, CTy.int IntKind.u64] false
      [(Val.ptr bd od, (CTy.typedef "uint8_t" (CTy.int IntKind.u8)).ptr),
       (Val.ptr bs os_, (CTy.typedef "uint8_t" (CTy.int IntKind.u8)).const_.ptr),
       (Val.int IntKind.u64 n, CTy.int IntKind.u64)] =
      some [Val.ptr bd od, Val.ptr bs os_, Val.int IntKind.u64 n] := by
    unfold coerceCallArgs
    simp [castVal, ofIntCast, IntKind.signed, CTy.unqual, CTy.intKind?, CTy.isVoid]
  rw [hcoerce]
  dsimp only
  refine ⟨hpre_orig, ?_⟩
  intro rv m' os' hpost
  rcases hpost with ⟨bd1, bs1, od1, os1, n1, hargs1, hrv1, hos1, hnb1, hother1, hwr1⟩
  injection hargs1 with ha1 ha23
  injection ha1 with hbd1 hod1
  injection ha23 with ha2 ha34
  injection ha2 with hbs1 hos1'
  injection ha34 with ha3
  injection ha3 with _ hn1
  subst hbd1 hod1 hbs1 hos1' hn1 hrv1 hos1
  obtain ⟨blk_d', hbd_m', hwa⟩ := hwr1 blk_d bytes hbd_m hrd0
  have hsz_eq : blk_d'.size = blk_d.size := hwa.1.1
  have hle : od.toInt + (n.toNat : Int) ≤ (blk_d'.size : Int) := by
    have h1 := hin_d'.1
    have h2 : od.toInt.toNat + n.toNat ≤ blk_d'.size := hsz_eq ▸ hin_d'.2
    omega
  have hadd := evalPtrAdd_u8 (k := n.toNat) hsz1 hbd_m' hin_d'.1 hle
  have hframe : FramePreserved m m' (writes [.ptr bd od]) := by
    constructor
    · intro x _ hnot
      exact hother1 x (fun h => hnot ⟨.ptr bd od, List.Mem.head _, by subst h; rfl⟩)
    · intro x blkx habs hpres hnot
      rw [hother1 x (fun h => hnot ⟨.ptr bd od, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
      cases hpres
  iterate 6 vc_unfold
  simp only [applyBinary, CTy.isPtr, CTy.unqual, CTy.intKind?, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte, valAsInt?, IntKind.signed, hadd, Option.map, vcCast, vcPureCast?, CTy.isVoid]
  exact ⟨bd, bs, od, os_, n, rfl, rfl,
    ⟨bd, bs, od, os_, n, rfl, rfl, rfl, hnb1, hother1, hwr1⟩, hframe⟩

/-! ## 2. `nghttp3_downcase` -/

private abbrev dcParams (b : BlockId) (off : Int64) (len : BitVec IntKind.u64.bits) : RegEnv :=
  [("len", .int .u64 len, sizeTy), ("s", .ptr b off, .ptr u8Ty)]

private def dcMeasure (s : SymState) : Nat :=
  match s.regs.lookup "len", s.regs.lookup "i" with
  | some (.int .u64 len, _), some (.int .u64 i, _) => len.toNat - i.toNat
  | _, _ => 0

private def dcMemInv (mem : Mem) (b : BlockId) (off : Int64) (len : Nat) (blk0 : Block)
    (i : Nat) (m : Mem) : Prop :=
  (∀ x, x ≠ b → m.blocks x = mem.blocks x) ∧
  ∃ blk, m.blocks b = some blk ∧
    blk.size = blk0.size ∧ blk.align = blk0.align ∧ blk.perm = .rw ∧
    blk.kind = blk0.kind ∧ blk.baseAddr = blk0.baseAddr ∧
    (∀ k, k < off.toInt.toNat ∨ off.toInt.toNat + len ≤ k → blk.bytes k = blk0.bytes k) ∧
    (∀ j < i, ∀ bv, blk0.bytes (off.toInt.toNat + j) = .byte bv →
      blk.bytes (off.toInt.toNat + j) = .byte (downcaseByte bv.toNat)) ∧
    (∀ j, i ≤ j → j < len → blk.bytes (off.toInt.toNat + j) = blk0.bytes (off.toInt.toNat + j))

private def dcInv (mem : Mem) (os0 : OSState) (b : BlockId) (off : Int64)
    (len : BitVec IntKind.u64.bits) (blk0 : Block)
    (_ : SymState) (remaining : Nat) (s : SymState) : Prop :=
  ∃ i ≤ len.toNat, remaining = len.toNat - i ∧
    s.os = os0 ∧
    s.regs = ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy) :: dcParams b off len ∧
    s.stack = [] ∧
    dcMemInv mem b off len.toNat blk0 i s.mem

private def dcConfig (mem : Mem) (os0 : OSState) (b : BlockId) (off : Int64)
    (len : BitVec IntKind.u64.bits) (blk0 : Block) : AnnConfig where
  loops := fun _ => some ⟨dcInv mem os0 b off len blk0, dcMeasure⟩

private theorem readVal_u8_at {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {i : Nat} {bv : UInt8}
    (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt) (hi : off.toInt.toNat + i < blk.size)
    (hbyte : blk.bytes (off.toInt.toNat + i) = .byte bv) :
    readVal tags m b (Int64.ofInt (off.toInt + (i : Int))) u8Ty =
      some (.int .u8 (BitVec.ofNat IntKind.u8.bits bv.toNat)) := by
  have hlt63 : off.toInt + (i : Int) < 2 ^ 63 := by
    have := blk.sizeLt
    rw [ptrDiffLimit_val] at this
    omega
  have hoff : (Int64.ofInt (off.toInt + (i : Int))).toInt = off.toInt + (i : Int) :=
    int64_ofInt_toInt (by omega) hlt63
  have hnat : (off.toInt + (i : Int)).toNat = off.toInt.toNat + i := by omega
  unfold readVal
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb,
    show IntKind.u8.align = 1 from rfl, show IntKind.u8.bytes = 1 from rfl,
    Mem.isAligned, hoff, Mem.readBytes, Mem.inBounds, hnat,
    List.range, List.range.loop, List.map, Nat.add_zero]
  have hlo' : (0 : Int) ≤ off.toInt + (i : Int) := by omega
  have hhi' : off.toInt.toNat + i + 1 ≤ blk.size := by omega
  have hmod1 : (blk.baseAddr.toNat + (off.toInt.toNat + i)) % 1 = 0 := Nat.mod_one _
  have hpos1 : (1 : Nat) > 0 := by decide
  simp only [hlo', hhi', hmod1, hpos1, decide_true, beq_self_eq_true, Bool.and_self,
    guard, ↓reduceIte, pure, Pure.pure, hbyte]
  simp [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits]

private theorem writeVal_u8_at {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {i : Nat} {v : UInt8}
    (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (hlo : 0 ≤ off.toInt) (hi : off.toInt.toNat + i < blk.size) :
    ∃ m' blk',
      writeVal m b (Int64.ofInt (off.toInt + (i : Int))) u8Ty (.int .u8 (BitVec.ofNat IntKind.u8.bits v.toNat)) = some m' ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      m'.blocks b = some blk' ∧
      blk'.size = blk.size ∧ blk'.align = blk.align ∧ blk'.perm = .rw ∧
      blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr ∧
      blk'.bytes (off.toInt.toNat + i) = .byte v ∧
      (∀ k, k ≠ off.toInt.toNat + i → blk'.bytes k = blk.bytes k) := by
  have hlt63 : off.toInt + (i : Int) < 2 ^ 63 := by
    have := blk.sizeLt
    rw [ptrDiffLimit_val] at this
    omega
  have hoff : (Int64.ofInt (off.toInt + (i : Int))).toInt = off.toInt + (i : Int) :=
    int64_ofInt_toInt (by omega) hlt63
  have hnat : (off.toInt + (i : Int)).toNat = off.toInt.toNat + i := by omega
  have hlo' : (0 : Int) ≤ off.toInt + (i : Int) := by omega
  have hhi' : off.toInt.toNat + i + 1 ≤ blk.size := by omega
  have henc : Mem.encodeInt .u8 (BitVec.ofNat IntKind.u8.bits v.toNat) = [.byte v] := by
    unfold Mem.encodeInt
    simp only [show IntKind.u8.bytes = 1 from rfl, List.range, List.range.loop, List.map,
      Nat.mul_zero, Nat.shiftRight_zero]
    congr 1
    have hvlt : v.toNat < 256 := v.toBitVec.isLt
    have hmod : (BitVec.ofNat IntKind.u8.bits v.toNat).toNat % 256 = v.toNat := by
      simp [IntKind.bits, Nat.mod_eq_of_lt hvlt]
    rw [hmod]
    simp
  let blk1 : Block :=
    { blk with
      perm := .rw
      bytes := fun k =>
        if off.toInt.toNat + i ≤ k ∧ k < off.toInt.toNat + i + 1 then
          [MemByte.byte v][k - (off.toInt.toNat + i)]?.getD .undef
        else blk.bytes k }
  have hwb : ∃ m', m.writeBytes b (Int64.ofInt (off.toInt + (i : Int))) [.byte v] = some m' ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧ m'.blocks b = some blk1 := by
    unfold Mem.writeBytes
    split
    · rename_i hnone; rw [hb] at hnone; cases hnone
    · rename_i blk' hsome
      rw [hb] at hsome; injection hsome with hbeq; subst hbeq
      simp only [hperm, Mem.inBounds, hoff, hnat, List.length_singleton,
        beq_self_eq_true, hlo', hhi', decide_true, Bool.and_self, ↓reduceIte]
      refine ⟨_, rfl, fun x hx => ?_, ?_⟩
      · simp [beq_false_of_ne hx]
      · simp [blk1]
  obtain ⟨m', hwb, hne', hb'⟩ := hwb
  have hwv : writeVal m b (Int64.ofInt (off.toInt + (i : Int))) u8Ty (.int .u8 (BitVec.ofNat IntKind.u8.bits v.toNat)) = some m' := by
    unfold writeVal
    simp only [CTy.unqual, CTy.intKind?, CTy.isConst, bind, Option.bind, hb,
      show IntKind.u8.align = 1 from rfl, Mem.isAligned, hoff, hnat,
      valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
      bitVec_ofInt_toNat, henc]
    have hmod1 : (blk.baseAddr.toNat + (off.toInt.toNat + i)) % 1 = 0 := Nat.mod_one _
    have hpos1 : (1 : Nat) > 0 := by decide
    simp only [hlo', hpos1, hmod1, decide_true, beq_self_eq_true, Bool.and_self,
      guard, ↓reduceIte, pure, Pure.pure, Bool.not_false, hwb]
  refine ⟨m', blk1, hwv, hne', hb', rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [blk1]
  · intro k hk
    have hnot : ¬ (off.toInt.toNat + i ≤ k ∧ k < off.toInt.toNat + i + 1) := by omega
    dsimp only [blk1]
    exact ite_eq_right (fun h => absurd h hnot)

private theorem readVal_tbl_of_block_eq {tags : TypeEnv} {m1 m2 : Mem} {off : Int64}
    (h : m2.blocks 5 = m1.blocks 5) :
    readVal tags m2 5 off (.const_ u8Ty) = readVal tags m1 5 off (.const_ u8Ty) := by
  unfold readVal
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, Mem.readBytes, h]

theorem downcase_body (prog : Prog) (mem : Mem) (os0 : OSState)
    (b : BlockId) (off : Int64) (len : BitVec IntKind.u64.bits) (blk0 blk5 : Block)
    (hlookup : (prog.fnStatics "nghttp3_downcase" ++ prog.globalEnv).lookup "nghttp3_downcase_tbl" = some (5, downcaseTblTy))
    (hszU8 : sizeofTy prog.tags u8Ty = 1)
    (hszCU8 : sizeofTy prog.tags (.const_ u8Ty) = 1)
    (hb : mem.blocks b = some blk0)
    (hperm : blk0.perm = .rw)
    (hbd : Mem.inBounds blk0 off len.toNat = true)
    (hinit : ∀ j < len.toNat, ∃ bv : UInt8, blk0.bytes (off.toInt.toNat + j) = .byte bv)
    (hne5 : b ≠ 5)
    (h5 : mem.blocks 5 = some blk5)
    (h5sz : blk5.size = 256)
    (htbl : ∀ c : BitVec 8,
      readVal prog.tags mem 5 (Int64.ofInt (c.toNat : Int)) (.const_ u8Ty) =
        some (.int .u8 (BitVec.ofNat 8 (downcaseByte c.toNat).toNat))) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) strTU_fn_nghttp3_downcase
      (annotateCStmt (dcConfig mem os0 b off len blk0) strTU_fn_nghttp3_downcase.body)
      (fun m os args => m = mem ∧ os = os0 ∧ args = [.ptr b off, .int .u64 len])
      (fun _ _ _ rv m' _ => rv = .void ∧
        FramePreserved mem m' (writes [.ptr b off]) ∧
        ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk0.size ∧
          (∀ k, k < off.toInt.toNat ∨ off.toInt.toNat + len.toNat ≤ k → blk'.bytes k = blk0.bytes k) ∧
          (∀ j < len.toNat, ∀ bv, blk0.bytes (off.toInt.toNat + j) = .byte bv →
            blk'.bytes (off.toInt.toNat + j) = .byte (downcaseByte bv.toNat))) := by
  rintro m os args _ _ ⟨rfl, rfl, rfl⟩
  have hbd' := inBounds_iff.mp hbd
  dsimp only [strTU_fn_nghttp3_downcase, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    dcConfig, fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  iterate 8 vc_unfold
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · -- Loop entry: i = 0
    rintro _ rfl
    refine ⟨0, Nat.zero_le _, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      blk0, hb, rfl, rfl, hperm, rfl, rfl, fun _ _ => rfl,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ _ _ => rfl⟩
  · -- Loop step and exit
    rintro _ s ⟨i, hi, rfl, hos, hregs, hstk, hother, blk, hbm, hszb, halb, hpermb, hkindb, hbaseb, hout, hdone, htodo⟩
    cases s with | mk regs stk smem sos =>
    dsimp only at hos hregs hstk hother hbm
    subst hos hregs hstk
    simp only [dcParams]
    iterate 7 vc_unfold
    have hi64 : i < 2 ^ IntKind.u64.bits := Nat.lt_of_le_of_lt hi len.isLt
    have ui : (BitVec.ofNat IntKind.u64.bits i).toNat = i := Nat.mod_eq_of_lt hi64
    rw [ui]
    by_cases hilt : i < len.toNat
    · -- Loop body: s[i] = nghttp3_downcase_tbl[s[i]]
      have hcmp : decide ((i : Int) < (len.toNat : Int)) = true := by simp [hilt]
      rw [hcmp]
      refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
      obtain ⟨bv0, hbv0⟩ := hinit i hilt
      have hcur : blk.bytes (off.toInt.toNat + i) = .byte bv0 :=
        (htodo i (Nat.le_refl i) hilt).trans hbv0
      have hi_lt_blk : off.toInt.toNat + i < blk.size := by omega
      have hadd_s : evalPtrAdd strict prog.tags smem (.ptr b off) u8Ty (i : Int) =
          some (.ptr b (Int64.ofInt (off.toInt + (i : Int)))) :=
        evalPtrAdd_u8 hszU8 hbm hbd'.1 (by omega)
      have hread_s : readVal prog.tags smem b (Int64.ofInt (off.toInt + (i : Int))) u8Ty =
          some (.int .u8 (BitVec.ofNat IntKind.u8.bits bv0.toNat)) :=
        readVal_u8_at hbm hbd'.1 hi_lt_blk hcur
      have h5m : smem.blocks 5 = some blk5 := (hother 5 (Ne.symm hne5)).trans h5
      have hbv0_lt : bv0.toNat < 256 := bv0.toBitVec.isLt
      have hbv0_nat : (BitVec.ofNat IntKind.u8.bits bv0.toNat).toNat = bv0.toNat := Nat.mod_eq_of_lt hbv0_lt
      have hadd_tbl : evalPtrAdd strict prog.tags smem (.ptr 5 0) (.const_ u8Ty)
            ((BitVec.ofNat IntKind.u8.bits bv0.toNat).toNat : Int) =
          some (.ptr 5 (Int64.ofInt ((BitVec.ofNat IntKind.u8.bits bv0.toNat).toNat : Int))) := by
        have h := evalPtrAdd_u8 (k := (BitVec.ofNat IntKind.u8.bits bv0.toNat).toNat) hszCU8 h5m
          (show (0 : Int) ≤ (0 : Int64).toInt from by decide)
          (by rw [show (0 : Int64).toInt = 0 from rfl, h5sz, hbv0_nat]; omega)
        simpa [show (0 : Int64).toInt = 0 from rfl, Int.zero_add] using h
      have hread_tbl : readVal prog.tags smem 5
            (Int64.ofInt ((BitVec.ofNat IntKind.u8.bits bv0.toNat).toNat : Int)) (.const_ u8Ty) =
          some (.int .u8 (BitVec.ofNat IntKind.u8.bits (downcaseByte bv0.toNat).toNat)) := by
        rw [readVal_tbl_of_block_eq (hother 5 (Ne.symm hne5)), hbv0_nat]
        have h := htbl (BitVec.ofNat 8 bv0.toNat)
        have hnat8 : (BitVec.ofNat 8 bv0.toNat).toNat = bv0.toNat := Nat.mod_eq_of_lt hbv0_lt
        rw [hnat8] at h
        exact h
      obtain ⟨m1, blk1, hw1, hother1, hb1, hsz1, hal1, hperm1, hkind1, hbase1, hset1, hkeep1⟩ :=
        writeVal_u8_at hbm hpermb hbd'.1 hi_lt_blk (v := downcaseByte bv0.toNat)
      iterate 4 vc_unfold
      rw [ui, hadd_s]; dsimp only
      iterate 4 vc_unfold
      rw [hlookup]; dsimp only
      iterate 4 vc_unfold
      refine ⟨⟨blk, hbm⟩, ?_⟩
      rw [hread_s]; dsimp only
      simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte]
      rw [hadd_tbl]; dsimp only
      refine ⟨trivial, ⟨blk5, h5m⟩, ?_⟩
      rw [hread_tbl]; dsimp only
      refine ⟨⟨blk, hbm⟩, ?_⟩
      simp only [vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?, CTy.unqual,
        Bool.false_eq_true, ↓reduceIte, ofIntCast, valIntNum, IntKind.signed, bitVec_ofInt_toNat]
      refine ⟨⟨_, rfl⟩, ?_⟩
      rw [hw1]; dsimp only
      have hnext_eq :
          BitVec.ofNat IntKind.u64.bits i + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
          BitVec.ofNat IntKind.u64.bits (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        have hi1 : i + 1 < 2 ^ IntKind.u64.bits := Nat.lt_of_le_of_lt hilt len.isLt
        have h1 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := rfl
        rw [BitVec.toNat_add, ui, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi1]
      rw [hnext_eq]
      refine ⟨⟨_, rfl⟩, ?_⟩
      intro vnext hvnext; rw [hvnext]
      have hmeas : dcMeasure { regs := [("i", Val.int IntKind.u64 (BitVec.ofNat IntKind.u64.bits (i + 1)), sizeTy),
          ("len", Val.int IntKind.u64 len, sizeTy), ("s", Val.ptr b off, u8Ty.ptr)], mem := m1, os := sos } =
          len.toNat - (i + 1) := by
        have hi1 : i + 1 < 2 ^ IntKind.u64.bits := Nat.lt_of_le_of_lt hilt len.isLt
        unfold dcMeasure
        change len.toNat - (BitVec.ofNat IntKind.u64.bits (i + 1)).toNat = len.toNat - (i + 1)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi1]
      rw [hmeas]
      refine ⟨by omega, ?_⟩
      -- Next iteration invariant
      refine ⟨i + 1, hilt, rfl, rfl, rfl, rfl,
        fun x hx => (hother1 x hx).trans (hother x hx),
        blk1, hb1, hsz1.trans hszb, hal1.trans halb, hperm1, hkind1.trans hkindb, hbase1.trans hbaseb,
        ?_, ?_, ?_⟩
      · intro k hk
        exact (hkeep1 k (by omega)).trans (hout k hk)
      · intro j hj bv hbv
        by_cases hji : j = i
        · subst hji
          rw [hbv0] at hbv; injection hbv with hbv_eq; subst hbv_eq
          exact hset1
        · exact (hkeep1 _ (by omega)).trans (hdone j (by omega) bv hbv)
      · intro j hj1 hj2
        exact (hkeep1 _ (by omega)).trans (htodo j (by omega) hj2)
    · -- Loop exit: i = len.toNat
      have hcmp : decide ((i : Int) < (len.toNat : Int)) = false := by simp [hilt]
      rw [hcmp]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hieq : i = len.toNat := by omega
      subst hieq
      refine ⟨?_, blk, hbm, hszb, hout, hdone⟩
      constructor
      · intro x _ hnot
        exact hother x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩)
      · intro x blkx habs hpres hnot
        rw [hother x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
        cases hpres

end Nghttp3.Proof.Str
