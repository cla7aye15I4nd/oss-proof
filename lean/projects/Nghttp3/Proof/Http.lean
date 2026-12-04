import Nghttp3.Proof.Init
import VCGen.AutoCore

set_option maxRecDepth 20000

namespace Nghttp3.Proof.Http

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call
open Nghttp3.Spec Nghttp3.Lib.Http

private abbrev sizeTy := CTy.typedef "size_t" (.int .u64)
private abbrev cu8PtrTy := CTy.ptr (.const_ u8sTy)

/-! ## Shared Pointer, Byte-Read, and Switch Helpers -/

private theorem findSwitch_block (n : Int) (ss : List AnnStmt) :
    AnnStmt.findSwitchAnnTarget n (.block ss) =
      ((AnnStmt.findSwitchAnnList n false ss).map .block).orElse
        (fun _ => (AnnStmt.findSwitchAnnList n true ss).map .block) := rfl

private theorem findSwitch_case (n v : Int) (d : Bool) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.caseStmt v .nop :: tl) =
      if !d && n == v then some (.nop :: tl) else AnnStmt.findSwitchAnnList n d tl := by
  rw [Bool.beq_comm (a := n) (b := v)]
  change (match (if !d && v == n then some AnnStmt.nop else none) with
    | some found => some (found :: tl) | none => AnnStmt.findSwitchAnnList n d tl) = _
  cases (!d && v == n) <;> rfl

private theorem findSwitch_default (n : Int) (d : Bool) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.defaultStmt .nop :: tl) =
      if d then some (.nop :: tl) else AnnStmt.findSwitchAnnList n d tl := by
  cases d <;> rfl

private theorem findSwitch_case_ne (n v : Int) (d : Bool) (hne : (n == v) = false) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.caseStmt v .nop :: tl) = AnnStmt.findSwitchAnnList n d tl := by
  rw [findSwitch_case, hne]; cases d <;> rfl

private theorem findSwitch_case_true (n v : Int) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n true (.caseStmt v .nop :: tl) = AnnStmt.findSwitchAnnList n true tl := by
  rw [findSwitch_case]; rfl

private theorem findSwitch_default_false (n : Int) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n false (.defaultStmt .nop :: tl) = AnnStmt.findSwitchAnnList n false tl := rfl

private theorem findSwitch_default_true (n : Int) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n true (.defaultStmt .nop :: tl) = some (.nop :: tl) := rfl

private def i32Of (v : BitVec IntKind.i32.bits) : Int32 := Int32.ofBitVec (v.cast rfl)

private theorem findSwitch_return (n : Int) (d : Bool) (e : Option C99.CExpr) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.returnStmt e :: tl) = AnnStmt.findSwitchAnnList n d tl := rfl

private theorem findSwitch_if_block_return (n : Int) (d : Bool) (c : CExpr) (e : Option CExpr) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.ifStmt c (.block [.returnStmt e]) none :: tl) =
      AnnStmt.findSwitchAnnList n d tl := rfl

private theorem findSwitch_break (n : Int) (d : Bool) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.breakStmt :: tl) = AnnStmt.findSwitchAnnList n d tl := rfl

private theorem findSwitch_nil (n : Int) (d : Bool) : AnnStmt.findSwitchAnnList n d [] = none := rfl

private theorem evalPtrAdd_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    {el : CTy} {k : Int}
    (hsz1 : sizeofTy tags el = 1)
    (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + k) (hhi : off.toInt + k ≤ (blk.size : Int)) :
    evalPtrAdd strict tags m (.ptr b off) el k =
      some (.ptr b (Int64.ofInt (off.toInt + k))) := by
  unfold evalPtrAdd strict
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hsz1, bind, Option.bind]
  have hmul : k * max 1 ((1 : Nat) : Int) = k := by change k * 1 = k; omega
  simp only [hmul, hlo, hhi, decide_true, Bool.and_self, guard_true, pure, Pure.pure]

private theorem readVal_u8s_at {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {i : Nat} {bv : UInt8}
    (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt) (hi : off.toInt.toNat + i < blk.size)
    (hbyte : blk.bytes (off.toInt.toNat + i) = .byte bv) :
    readVal tags m b (Int64.ofInt (off.toInt + (i : Int))) (.const_ u8sTy) =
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

private theorem int64_eq_of_toInt_eq {o1 o2 : Int64} (h : o1.toInt = o2.toInt) : o1 = o2 := by
  cases o1 with | ofUInt64 u1 =>
  cases u1 with | ofBitVec b1 =>
  cases o2 with | ofUInt64 u2 =>
  cases u2 with | ofBitVec b2 =>
  congr 2
  exact BitVec.eq_of_toInt_eq h

private theorem int64_add_zero {off : Int64} (hlo : 0 ≤ off.toInt) (hhi : off.toInt < 2 ^ 63) :
    Int64.ofInt (off.toInt + ((0 : Nat) : Int)) = off := by
  apply int64_eq_of_toInt_eq
  rw [int64_ofInt_toInt (by omega) (by omega)]
  omega

private theorem sizeof_ptr_lt (tags : TypeEnv) (ty : CTy) :
    max 1 (sizeofTy tags (.ptr ty)) < ptrDiffLimit := by
  unfold sizeofTy sizeofAux; decide

private theorem alignof_ptr_pos (tags : TypeEnv) (ty : CTy) :
    0 < max 1 (alignofTy tags (.ptr ty)) := by
  unfold alignofTy alignofAux; decide

private theorem i32_ofInt_u8 (b : UInt8) :
    (BitVec.ofInt IntKind.i32.bits (b.toNat : Int)).toInt = (b.toNat : Int) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  change (BitVec.ofInt 32 (b.toNat : Int)).toInt = (b.toNat : Int)
  rw [BitVec.toInt_ofInt, Int.bmod]
  have hmod : (b.toNat : Int) % ((2 ^ 32 : Nat) : Int) = (b.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  split <;> omega

private def ptrSpanMeasure (ptrVar lastVar : String) (s : SymState) : Nat :=
  match s.regs.lookup ptrVar, s.regs.lookup lastVar with
  | some (.ptr _ cur, _), some (.ptr _ lst, _) => (lst.toInt - cur.toInt).toNat
  | _, _ => 0

private theorem validHdNameByte_vals (i : Nat) (hi : i < 256) :
    validHdNameByte i = 0 ∨ validHdNameByte i = 1 ∨ validHdNameByte i = 255 := by
  have hall : (List.range 256).all (fun j => validHdNameByte j == 0 || validHdNameByte j == 1 || validHdNameByte j == 255) = true := by decide
  have hmem := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, beq_iff_eq] at hmem
  rcases hmem with (h0 | h1) | h255
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h255)

private theorem validHdValByte_vals (i : Nat) (hi : i < 256) :
    validHdValByte i = 0 ∨ validHdValByte i = 1 := by
  have hall : (List.range 256).all (fun j => validHdValByte j == 0 || validHdValByte j == 1) = true := by decide
  have hmem := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, beq_iff_eq] at hmem
  exact hmem

/-! ## 1. `is_ws` -/

theorem is_ws_body (prog : Prog) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) httpTU_fn_is_ws
      (annotateCStmt {} httpTU_fn_is_ws.body)
      (fun _ _ args => ∃ c : BitVec IntKind.u8.bits, args = [.int .u8 c])
      (fun m os args rv m' os' => ∃ c : BitVec IntKind.u8.bits, args = [.int .u8 c] ∧
        rv = .int .i32 (if c.toNat = 32 ∨ c.toNat = 9 then 1 else 0) ∧
        (∀ b, m'.blocks b = m.blocks b) ∧ m.nextBlock ≤ m'.nextBlock ∧ os' = os) := by
  rintro m os args _ _ ⟨c, rfl⟩
  dsimp only [httpTU_fn_is_ws, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 5 vc_unfold
  refine ⟨.u8, (c.toNat : Int), by simp, ?_⟩
  by_cases h32 : c.toNat = 32
  · have hhit : AnnStmt.findSwitchAnnTarget (c.toNat : Int)
        (.block [.caseStmt 32 .nop, .caseStmt 9 .nop, .returnStmt (some (.lit 1)), .defaultStmt .nop,
          .returnStmt (some (.lit 0))]) =
        some (.block [.nop, .caseStmt 9 .nop, .returnStmt (some (.lit 1)), .defaultStmt .nop,
          .returnStmt (some (.lit 0))]) := by
      rw [h32]; rfl
    simp only [hhit]
    refine ⟨by rw [h32]; rfl, ?_⟩
    iterate 8 vc_unfold
    refine ⟨c, rfl, ?_, Nat.le_refl _⟩
    simp [h32]
  · by_cases h9 : c.toNat = 9
    · have hhit : AnnStmt.findSwitchAnnTarget (c.toNat : Int)
          (.block [.caseStmt 32 .nop, .caseStmt 9 .nop, .returnStmt (some (.lit 1)), .defaultStmt .nop,
            .returnStmt (some (.lit 0))]) =
          some (.block [.nop, .returnStmt (some (.lit 1)), .defaultStmt .nop,
            .returnStmt (some (.lit 0))]) := by
        rw [h9]; rfl
      simp only [hhit]
      refine ⟨by rw [h9]; rfl, ?_⟩
      iterate 7 vc_unfold
      refine ⟨c, rfl, ?_, Nat.le_refl _⟩
      simp [h9]
    · have hne32 : ((c.toNat : Int) == 32) = false := beq_false_of_ne (by omega)
      have hne9 : ((c.toNat : Int) == 9) = false := beq_false_of_ne (by omega)
      have hhit : AnnStmt.findSwitchAnnTarget (c.toNat : Int)
            (.block [.caseStmt 32 .nop, .caseStmt 9 .nop, .returnStmt (some (.lit 1)), .defaultStmt .nop,
              .returnStmt (some (.lit 0))]) =
            some (.block [.nop, .returnStmt (some (.lit 0))]) := by
        rw [findSwitch_block]
        simp only [findSwitch_case, findSwitch_return, findSwitch_default, findSwitch_nil,
          hne32, hne9, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.map_some, Option.orElse]
      have hsem : Sem.findSwitchTarget (c.toNat : Int)
            (AnnStmt.erase (.block [.caseStmt 32 .nop, .caseStmt 9 .nop, .returnStmt (some (.lit 1)),
              .defaultStmt .nop, .returnStmt (some (.lit 0))])) =
            some (AnnStmt.erase (.block [.nop, .returnStmt (some (.lit 0))])) := by
        have h1 := AnnStmt.findSwitchAnnTarget_erase (c.toNat : Int)
          (.block [.caseStmt 32 .nop, .caseStmt 9 .nop, .returnStmt (some (.lit 1)),
            .defaultStmt .nop, .returnStmt (some (.lit 0))])
        rw [hhit] at h1
        exact h1
      simp only [hhit]
      refine ⟨hsem, ?_⟩
      iterate 7 vc_unfold
      refine ⟨c, rfl, ?_, Nat.le_refl _⟩
      simp [h32, h9]

private def isWsCallSpec (prog : Prog)
    (hfn : prog.fns "is_ws" = some httpTU_fn_is_ws) :
    CallSpec prog strict Libc.ExtStep :=
  CallSpec.of_vcFn (SpecEnv.empty prog strict Libc.ExtStep) httpTU_fn_is_ws
    (annotateCStmt {} httpTU_fn_is_ws.body)
    (fun _ _ args => ∃ c : BitVec IntKind.u8.bits, args = [.int .u8 c])
    (fun m os args rv m' os' => ∃ c : BitVec IntKind.u8.bits, args = [.int .u8 c] ∧
      rv = .int .i32 (if c.toNat = 32 ∨ c.toNat = 9 then 1 else 0) ∧
      (∀ b, m'.blocks b = m.blocks b) ∧ m.nextBlock ≤ m'.nextBlock ∧ os' = os)
    hfn (erase_annotateCStmt {} _)
    (fun p hp => by
      change p ∈ [⟨"c", u8sTy⟩] at hp
      rw [List.mem_singleton] at hp; subst hp; rfl)
    (Or.inl rfl)
    (fun _ _ _ _ _ _ _ hle heq ⟨c, h1, h2, hblks, hnb, hos⟩ =>
      ⟨c, h1, h2, fun b => (heq b).trans (hblks b), Nat.le_trans hnb hle, hos⟩)
    (fun _ _ _ _ _ _ hpre => hpre)
    (fun ⟨_, _, _, hblks, hnb, _⟩ => ⟨hnb, fun b blk hb _ => (hblks b).trans hb⟩)
    (fun bs hnb_c hnone hother _ _ _ ⟨c, h1, h2, hblks, hnb, hos⟩ => by
      refine ⟨c, h1, h2, fun b => ?_, Nat.le_trans hnb_c hnb, hos⟩
      unfold dropBlks
      by_cases hmem : b ∈ bs
      · simp [hmem, hnone b hmem]
      · simp [hmem, hblks b, hother b hmem])
    (is_ws_body prog)

private theorem isWs_spec_eq (prog : Prog)
    (hfWs : prog.fns "is_ws" = some httpTU_fn_is_ws) :
    Option.map CallSpec.toCallContract
      (SpecEnv.insert (isWsCallSpec prog hfWs) (SpecEnv.empty prog strict Libc.ExtStep) "is_ws") =
      some
        { sym := "is_ws"
          paramTys := [u8sTy]
          retTy := .int .i32
          variadic := false
          pre := fun _ _ args => ∃ c : BitVec IntKind.u8.bits, args = [.int .u8 c]
          post := fun m os args rv m' os' => ∃ c : BitVec IntKind.u8.bits, args = [.int .u8 c] ∧
            rv = .int .i32 (if c.toNat = 32 ∨ c.toNat = 9 then 1 else 0) ∧
            (∀ b, m'.blocks b = m.blocks b) ∧ m.nextBlock ≤ m'.nextBlock ∧ os' = os
          pre_mono := @(isWsCallSpec prog hfWs).pre_mono
          post_stack := @(isWsCallSpec prog hfWs).post_stack
          post_drop := @(isWsCallSpec prog hfWs).post_drop } := by
  simp only [SpecEnv.insert_apply, isWsCallSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
    httpTU_fn_is_ws, beq_self_eq_true, ↓reduceIte, Option.map_some, List.map]

/-! ## 2. `nghttp3_check_header_name` -/

private def hdNameInv (mem : Mem) (os0 : OSState) (b : BlockId) (off : Int64)
    (len : BitVec IntKind.u64.bits) (blk : Block) (start : Nat)
    (_ : SymState) (remaining : Nat) (s : SymState) : Prop :=
  ∃ i, start ≤ i ∧ i ≤ len.toNat ∧ remaining = len.toNat - i ∧
    s.mem = mem ∧ s.os = os0 ∧ s.stack = [] ∧
    s.regs = [("last", .ptr b (Int64.ofInt (off.toInt + (len.toNat : Int))), cu8PtrTy),
              ("len", .int .u64 (BitVec.ofNat IntKind.u64.bits (len.toNat - start)), sizeTy),
              ("name", .ptr b (Int64.ofInt (off.toInt + (i : Int))), cu8PtrTy)] ∧
    ∀ j, start ≤ j → j < i → ∃ c : UInt8, blk.bytes (off.toInt.toNat + j) = .byte c ∧ isValidHdNameByte c = true

private def hdNameConfig (mem : Mem) (os0 : OSState) (b : BlockId) (off : Int64)
    (len : BitVec IntKind.u64.bits) (blk : Block) (start : Nat) : AnnConfig where
  loops := fun _ => some ⟨hdNameInv mem os0 b off len blk start, ptrSpanMeasure "name" "last"⟩

private theorem hdName_loop_vc (prog : Prog) (mem : Mem) (os0 : OSState)
    (b : BlockId) (off : Int64) (len : BitVec IntKind.u64.bits) (uLen : UInt64)
    (huLen : uLen.toNat = len.toNat) (blk blk9 : Block)
    (b0 : UInt8) (start : Nat)
    (hlook9 : (prog.fnStatics "nghttp3_check_header_name" ++ prog.globalEnv).lookup "VALID_HD_NAME_CHARS" = some (9, i8TblTy))
    (hszU8 : sizeofTy prog.tags (.const_ u8sTy) = 1)
    (hszI8 : sizeofTy prog.tags (.const_ i8sTy) = 1)
    (hb : mem.blocks b = some blk)
    (hbd : Mem.inBounds blk off len.toNat = true)
    (hinit : ∀ j < len.toNat, ∃ c : UInt8, blk.bytes (off.toInt.toNat + j) = .byte c)
    (hb0 : blk.bytes off.toInt.toNat = .byte b0)
    (hstart : start = if b0 == 58 then 1 else 0)
    (hstart_lt : start < len.toNat)
    (h9 : mem.blocks 9 = some blk9)
    (h9sz : blk9.size = 256)
    (htbl9 : ∀ c : BitVec 8,
      readVal prog.tags mem 9 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
        some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validHdNameByte c.toNat).toNat))) :
    let cfg := hdNameConfig mem os0 b off len blk start
    let s0 : SymState :=
      { regs := [("last", .undef, cu8PtrTy),
                 ("len", .int .u64 (BitVec.ofNat IntKind.u64.bits (len.toNat - start)), sizeTy),
                 ("name", .ptr b (Int64.ofInt (off.toInt + (start : Int))), cu8PtrTy)],
        mem := mem, os := os0 }
    let baseEnv := prog.fnStatics "nghttp3_check_header_name" ++ prog.globalEnv
    let loopStmt := annotateCStmt cfg
      (CStmt.forStmt
        (some (.assign .eq (.var "last") (.binary .add (.var "name") (.var "len"))))
        (some (.binary .ne (.var "name") (.var "last")))
        (some (.incDec .preInc (.var "name")))
        (.block [.ifStmt (.binary .ne ((CExpr.var "VALID_HD_NAME_CHARS").index (CExpr.var "name").deref) (.lit 1))
          (.block [.returnStmt (some (.lit 0))]) none]))
    let retStmt := AnnStmt.returnStmt (some (.lit 1))
    vcStmtListGen true prog strict (SpecEnv.empty prog strict Libc.ExtStep).toContracts baseEnv (.int .i32)
      { normal := fun _ => False
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' _ => (∃ v : BitVec IntKind.i32.bits, rv = .int .i32 v ∧
          CheckHdNamePost mem (.ptr b off) uLen (i32Of v)) ∧
          ∀ x, m'.blocks x = mem.blocks x }
      s0 [loopStmt, retStmt] := by
  intro cfg s0 baseEnv loopStmt retStmt
  have hbd' := inBounds_iff.mp hbd
  have hlen_lt63 : off.toInt + (len.toNat : Int) < 2 ^ 63 := by
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hstart_off : (Int64.ofInt (off.toInt + (start : Int))).toInt = off.toInt + (start : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hlast_off : (Int64.ofInt (off.toInt + (len.toNat : Int))).toInt = off.toInt + (len.toNat : Int) :=
    int64_ofInt_toInt (by omega) hlen_lt63
  have hrem_nat : (BitVec.ofNat IntKind.u64.bits (len.toNat - start)).toNat = len.toNat - start := by
    have hlt : len.toNat - start < 2 ^ IntKind.u64.bits := Nat.lt_of_le_of_lt (Nat.sub_le _ _) len.isLt
    exact Nat.mod_eq_of_lt hlt
  have hadd_last : evalPtrAdd strict prog.tags mem
      (.ptr b (Int64.ofInt (off.toInt + (start : Int)))) (.const_ u8sTy)
      ((BitVec.ofNat IntKind.u64.bits (len.toNat - start)).toNat : Int) =
      some (.ptr b (Int64.ofInt (off.toInt + (len.toNat : Int)))) := by
    rw [hrem_nat]
    have h := evalPtrAdd_byte (k := ((len.toNat - start : Nat) : Int))
      hszU8 hb (by rw [hstart_off]; omega) (by rw [hstart_off]; omega)
    rw [hstart_off] at h
    have heq : off.toInt + (start : Int) + ((len.toNat - start : Nat) : Int) = off.toInt + (len.toNat : Int) := by omega
    rw [heq] at h
    exact h
  dsimp only [loopStmt, retStmt, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, cfg, hdNameConfig, s0]
  rw [vcStmtListGen_cons_mk]
  iterate 8 vc_unfold
  simp only [applyBinary, CTy.isPtr, CTy.unqual, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte, valAsInt?, IntKind.signed, hadd_last, Option.map]
  iterate 3 vc_unfold
  refine ⟨⟨Or.inr ⟨_, _, rfl⟩, fun _ h => ?_⟩, ?_⟩
  · -- Loop entry: i = start
    subst h
    refine ⟨start, Nat.le_refl _, Nat.le_of_lt hstart_lt, ?_, rfl, rfl, rfl, rfl, fun _ h1 h2 => by omega⟩
    unfold ptrSpanMeasure
    change ((Int64.ofInt (off.toInt + (len.toNat : Int))).toInt -
      (Int64.ofInt (off.toInt + (start : Int))).toInt).toNat = len.toNat - start
    rw [hlast_off, hstart_off]; omega
  · -- Loop body & exit
    rintro _ s ⟨i, hsi, hilen, rfl, hsmem, hsos, hsstk, hsregs, hdone⟩
    cases s with | mk regs stk smem sos =>
    dsimp only at hsmem hsos hsstk hsregs
    subst smem sos stk regs
    have hi_off : (Int64.ofInt (off.toInt + (i : Int))).toInt = off.toInt + (i : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    iterate 5 vc_unfold
    by_cases hilt : i < len.toNat
    · have heq_off : (Int64.ofInt (off.toInt + (i : Int)) == Int64.ofInt (off.toInt + (len.toNat : Int))) = false :=
        beq_false_of_ne (fun h => by have := congrArg Int64.toInt h; rw [hi_off, hlast_off] at this; omega)
      simp only [heq_off, Bool.not_false, ↓reduceIte]
      refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
      obtain ⟨c, hc⟩ := hinit i hilt
      have hread_c := readVal_u8s_at (tags := prog.tags) hb hbd'.1 (by omega) hc
      have hclt : c.toNat < 256 := c.toBitVec.isLt
      have hc_nat : (BitVec.ofNat IntKind.u8.bits c.toNat).toNat = c.toNat := Nat.mod_eq_of_lt hclt
      have hadd9 : evalPtrAdd strict prog.tags mem (.ptr 9 0) (.const_ i8sTy)
            ((BitVec.ofNat IntKind.u8.bits c.toNat).toNat : Int) =
          some (.ptr 9 (Int64.ofInt ((BitVec.ofNat IntKind.u8.bits c.toNat).toNat : Int))) := by
        have h := evalPtrAdd_byte (k := ((BitVec.ofNat IntKind.u8.bits c.toNat).toNat : Int))
          hszI8 h9 (by rw [show (0 : Int64).toInt = 0 from rfl]; omega)
          (by rw [show (0 : Int64).toInt = 0 from rfl, h9sz, hc_nat]; omega)
        simpa [show (0 : Int64).toInt = 0 from rfl, Int.zero_add] using h
      have hread9 : readVal prog.tags mem 9
            (Int64.ofInt ((BitVec.ofNat IntKind.u8.bits c.toNat).toNat : Int)) (.const_ i8sTy) =
          some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validHdNameByte c.toNat).toNat)) := by
        rw [hc_nat]
        have h := htbl9 (BitVec.ofNat 8 c.toNat)
        have hnat8 : (BitVec.ofNat 8 c.toNat).toNat = c.toNat := Nat.mod_eq_of_lt hclt
        rw [hnat8] at h
        exact h
      rw [hlook9]; dsimp only [vcReadBaseVar, bindingFn?]
      iterate 4 vc_unfold
      refine ⟨⟨blk, hb⟩, ?_⟩
      rw [hread_c]; dsimp only
      simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte]
      rw [hadd9]; dsimp only
      refine ⟨trivial, ⟨blk9, h9⟩, ?_⟩
      rw [hread9]; dsimp only
      have hvalid_eq := validHdNameByte_eq_one_iff c
      by_cases hok : isValidHdNameByte c = true
      · have hv1 : validHdNameByte c.toNat = 1 := by
          rw [hok] at hvalid_eq; exact beq_iff_eq.mp hvalid_eq
        have hadd1 : evalPtrAdd strict prog.tags mem
            (.ptr b (Int64.ofInt (off.toInt + (i : Int)))) (.const_ u8sTy) 1 =
            some (.ptr b (Int64.ofInt (off.toInt + ((i + 1 : Nat) : Int)))) := by
          have h := evalPtrAdd_byte (k := 1) hszU8 hb
            (by rw [hi_off]; omega) (by rw [hi_off]; omega)
          rw [hi_off] at h
          have heq : off.toInt + (i : Int) + 1 = off.toInt + ((i + 1 : Nat) : Int) := by omega
          rw [heq] at h; exact h
        rw [hv1]; vc_unfold
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        iterate 4 vc_unfold
        simp only [applyBinary, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte,
          valAsInt?, IntKind.signed, Option.map]
        rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hadd1]
        dsimp only [vcPureCast?, castVal, CTy.unqual, CTy.isPtr, CTy.isVoid]
        refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
        subst hoff'
        have hi1_off : (Int64.ofInt (off.toInt + ((i + 1 : Nat) : Int))).toInt =
            off.toInt + ((i + 1 : Nat) : Int) := int64_ofInt_toInt (by omega) (by omega)
        have hmeas : ptrSpanMeasure "name" "last"
            { regs := [("last", .ptr b (Int64.ofInt (off.toInt + (len.toNat : Int))), cu8PtrTy),
                       ("len", .int .u64 (BitVec.ofNat IntKind.u64.bits (len.toNat - start)), sizeTy),
                       ("name", .ptr b (Int64.ofInt (off.toInt + ((i + 1 : Nat) : Int))), cu8PtrTy)],
              mem := mem, os := os0 } = len.toNat - (i + 1) := by
          unfold ptrSpanMeasure
          change ((Int64.ofInt (off.toInt + (len.toNat : Int))).toInt -
            (Int64.ofInt (off.toInt + ((i + 1 : Nat) : Int))).toInt).toNat = len.toNat - (i + 1)
          rw [hlast_off, hi1_off]; omega
        rw [hmeas]
        refine ⟨by omega, i + 1, by omega, hilt, rfl, rfl, rfl, rfl, rfl, fun j hj1 hj2 => ?_⟩
        by_cases hji : j = i
        · subst hji; exact ⟨c, hc, hok⟩
        · exact hdone j hj1 (by omega)
      · have hokf : isValidHdNameByte c = false := Bool.eq_false_iff.mpr hok
        have hvne1 : validHdNameByte c.toNat ≠ 1 := by
          rw [hokf] at hvalid_eq; exact fun h => by rw [h] at hvalid_eq; cases hvalid_eq
        have hret0 : CheckHdNamePost mem (.ptr b off) uLen (i32Of 0) := by
          refine ⟨fun hlen0 => by omega, fun b' off' blk' hp' hb' _ => ?_⟩
          injection hp' with hbeq hoffeq; subst hbeq hoffeq
          rw [hb] at hb'; injection hb' with hblkeq; subst hblkeq
          refine ⟨Or.inl rfl, ⟨(fun h => absurd h (by decide)), fun ⟨b0', hb0', _, hall⟩ => ?_⟩⟩
          rw [hb0] at hb0'; injection hb0' with hb0eq; subst hb0eq
          obtain ⟨c', hc', hvalid'⟩ := hall i (by rw [← hstart]; exact hsi) (by omega)
          rw [hc] at hc'; injection hc' with hceq; subst hceq
          rw [hokf] at hvalid'; cases hvalid'
        rcases validHdNameByte_vals c.toNat hclt with h0 | h1 | h255
        · rw [h0]; vc_unfold
          refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
          iterate 6 vc_unfold
          exact ⟨0, rfl, hret0⟩
        · exact absurd h1 hvne1
        · rw [h255]; vc_unfold
          refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
          iterate 6 vc_unfold
          exact ⟨0, rfl, hret0⟩
    · -- Loop exit: i = len.toNat → return 1
      have hieq : i = len.toNat := by omega
      subst hieq
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      iterate 6 vc_unfold
      refine ⟨1, rfl, ?_⟩
      refine ⟨fun hlen0 => by omega, fun b' off' blk' hp' hb' _ => ?_⟩
      injection hp' with hbeq hoffeq; subst hbeq hoffeq
      rw [hb] at hb'; injection hb' with hblkeq; subst hblkeq
      refine ⟨Or.inr rfl, ⟨fun _ => ⟨b0, hb0, ?_⟩, fun _ => rfl⟩⟩
      rw [huLen]; dsimp only; rw [← hstart]; exact ⟨hstart_lt, hdone⟩

theorem check_header_name_body (prog : Prog) (mem : Mem) (os0 : OSState)
    (name : Val) (len : BitVec IntKind.u64.bits) (uLen : UInt64)
    (huLen : uLen.toNat = len.toNat) (blk9 : Block)
    (hpre : ReadableOrEmpty mem name uLen)
    (hlook9 : (prog.fnStatics "nghttp3_check_header_name" ++ prog.globalEnv).lookup "VALID_HD_NAME_CHARS" = some (9, i8TblTy))
    (hszU8 : sizeofTy prog.tags (.const_ u8sTy) = 1)
    (hszI8 : sizeofTy prog.tags (.const_ i8sTy) = 1)
    (h9 : mem.blocks 9 = some blk9)
    (h9sz : blk9.size = 256)
    (htbl9 : ∀ c : BitVec 8,
      readVal prog.tags mem 9 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
        some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validHdNameByte c.toNat).toNat))) :
    ∃ cfg : AnnConfig,
      vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) httpTU_fn_nghttp3_check_header_name
        (annotateCStmt cfg httpTU_fn_nghttp3_check_header_name.body)
        (fun m os args => m = mem ∧ os = os0 ∧ args = [name, .int .u64 len])
        (fun m _ _ rv m' _ => (∃ v : BitVec IntKind.i32.bits, rv = .int .i32 v ∧
          CheckHdNamePost m name uLen (i32Of v)) ∧
          ∀ x, m'.blocks x = m.blocks x) := by
  by_cases hlen0 : len.toNat = 0
  · refine ⟨{}, ?_⟩
    rintro m os args _ _ ⟨rfl, rfl, rfl⟩
    dsimp only [httpTU_fn_nghttp3_check_header_name, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons, List.length_nil,
      List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    iterate 10 vc_unfold
    refine ⟨sizeof_ptr_lt _ _, alignof_ptr_pos _ _, ?_⟩
    have heq0 : ((len.toNat : Int) == (0 : Nat)) = true := by rw [hlen0]; rfl
    simp only [heq0, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    refine ⟨0, rfl, fun _ => rfl, fun _ _ _ _ _ hgt => by omega⟩
  · have hrd : Readable mem name len.toNat := by
      rcases hpre with h0 | hr
      · omega
      · rw [huLen] at hr; exact hr
    obtain ⟨b, off, blk, rfl, hb, hbd, hinit⟩ := hrd
    have hbd' := inBounds_iff.mp hbd
    obtain ⟨b0, hb0⟩ := hinit 0 (Nat.pos_of_ne_zero hlen0)
    have hb0' : blk.bytes off.toInt.toNat = .byte b0 := by simpa [Nat.add_zero] using hb0
    let start : Nat := if b0 == 58 then 1 else 0
    refine ⟨hdNameConfig mem os0 b off len blk start, ?_⟩
    rintro m os args _ _ ⟨hm, hos, hargs⟩
    subst m os args
    dsimp only [httpTU_fn_nghttp3_check_header_name, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, hdNameConfig, fnEntryState, fnEntryPost, List.length_cons, List.length_nil,
      List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    generalize hloopStmt :
      AnnStmt.forLoop
        (some (.assign .eq (.var "last") (.binary .add (.var "name") (.var "len"))))
        (some (.binary .ne (.var "name") (.var "last")))
        (some (.incDec .preInc (.var "name")))
        (.block [.ifStmt (.binary .ne ((CExpr.var "VALID_HD_NAME_CHARS").index (CExpr.var "name").deref) (.lit 1))
          (.block [.returnStmt (some (.lit 0))]) none])
        (hdNameInv mem os0 b off len blk start) (ptrSpanMeasure "name" "last") = loopStmt
    iterate 6 vc_unfold
    refine ⟨sizeof_ptr_lt _ _, alignof_ptr_pos _ _, ?_⟩
    have hne0 : ((len.toNat : Int) == (0 : Nat)) = false := beq_false_of_ne (by omega)
    simp only [hne0, Bool.false_eq_true, decide_false, ↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hread0 : readVal prog.tags mem b off (.const_ u8sTy) =
        some (.int .u8 (BitVec.ofNat IntKind.u8.bits b0.toNat)) := by
      have h := readVal_u8s_at (tags := prog.tags) hb hbd'.1 (by omega) hb0
      have hoff0 := int64_add_zero hbd'.1 (by have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega)
      simpa [hoff0] using h
    have hb0_nat : (BitVec.ofNat IntKind.u8.bits b0.toNat).toNat = b0.toNat := Nat.mod_eq_of_lt b0.toBitVec.isLt
    have hb0_i32 := i32_ofInt_u8 b0
    have h58_lit : (BitVec.ofInt IntKind.i32.bits 58).toInt = 58 := rfl
    refine ⟨⟨blk, hb⟩, ?_⟩
    rw [hread0]; dsimp only
    vc_unfold
    have h1_u64 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := rfl
    by_cases hcolon : b0 = 58
    · have hcolon_b : (b0 == 58) = true := beq_iff_eq.mpr hcolon
      have hstart1 : start = 1 := by simp [start, hcolon_b]
      have hcmp58 : ((b0.toNat : Int) == 58) = true := by rw [hcolon]; rfl
      simp only [hb0_nat, hb0_i32, h58_lit, hcmp58, decide_true, ↓reduceIte]
      refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
      iterate 4 vc_unfold
      rw [h1_u64]
      by_cases hlen1 : len.toNat = 1
      · have heq1 : ((len.toNat : Int) == (1 : Nat)) = true := by rw [hlen1]; rfl
        simp only [heq1, decide_true, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
        iterate 4 vc_unfold
        refine ⟨0, rfl, ?_⟩
        refine ⟨fun h0 => by omega, fun b' off' blk' hp' hb' _ => ?_⟩
        injection hp' with hbeq hoffeq; subst hbeq hoffeq
        rw [hb] at hb'; injection hb' with hblkeq; subst hblkeq
        refine ⟨Or.inl rfl, ⟨(fun h => absurd h (by decide)), fun ⟨b0', hb0'', hlt1, _⟩ => ?_⟩⟩
        rw [hb0'] at hb0''; injection hb0'' with hbeq0; subst hbeq0
        simp only [hcolon_b, ↓reduceIte] at hlt1; omega
      · have hne1 : ((len.toNat : Int) == (1 : Nat)) = false := beq_false_of_ne (by omega)
        simp only [hne1, Bool.false_eq_true, decide_false, ↓reduceIte]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hadd1 : evalPtrAdd strict prog.tags mem (.ptr b off) (.const_ u8sTy) 1 =
            some (.ptr b (Int64.ofInt (off.toInt + (1 : Int)))) :=
          evalPtrAdd_byte (k := 1) hszU8 hb (by omega) (by omega)
        have hlen_sub : len + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
            BitVec.ofNat IntKind.u64.bits (len.toNat - 1) := by
          apply BitVec.eq_of_toNat_eq
          have hneg1 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt).toNat = 2 ^ 64 - 1 := rfl
          have h2 : 2 ^ IntKind.u64.bits = 2 ^ 64 := rfl
          have hlt64 : len.toNat < 2 ^ 64 := len.isLt
          rw [BitVec.toNat_add, hneg1, BitVec.toNat_ofNat, h2]
          omega
        iterate 4 vc_unfold
        simp only [applyBinary, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte,
          valAsInt?, IntKind.signed, Option.map]
        rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hadd1]
        dsimp only [vcPureCast?, castVal, CTy.unqual, CTy.isPtr, CTy.isVoid]
        refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩⟩
        rw [hoff', hbv', hlen_sub, ← hloopStmt]
        have hloop := hdName_loop_vc prog mem os0 b off len uLen huLen blk blk9 b0 start
          hlook9 hszU8 hszI8 hb hbd hinit hb0' rfl (by omega) h9 h9sz htbl9
        rw [vcStmtListGen_cons_mk] at hloop
        dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, hdNameConfig] at hloop
        simpa [hstart1] using hloop
    · have hcolon_f : (b0 == 58) = false := beq_false_of_ne hcolon
      have hstart0 : start = 0 := by simp [start, hcolon_f]
      have hcmp58 : ((b0.toNat : Int) == 58) = false :=
        beq_false_of_ne (by intro h; apply hcolon; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; change b0.toNat = 58; omega)
      simp only [hb0_nat, hb0_i32, h58_lit, hcmp58, Bool.false_eq_true, decide_false, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      rw [← hloopStmt]
      have hoff0 := int64_add_zero hbd'.1 (by have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega)
      have hlen_eq : BitVec.ofNat IntKind.u64.bits (len.toNat - 0) = len := by
        simp [Nat.sub_zero, BitVec.ofNat_toNat]
      have hloop := hdName_loop_vc prog mem os0 b off len uLen huLen blk blk9 b0 start
        hlook9 hszU8 hszI8 hb hbd hinit hb0' rfl (by omega) h9 h9sz htbl9
      rw [vcStmtListGen_cons_mk] at hloop
      dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, hdNameConfig] at hloop
      simpa [hstart0, hoff0, hlen_eq] using hloop

/-! ## 3. `nghttp3_check_header_value` -/

private def hdValInv (mem0 : Mem) (os0 : OSState) (b : BlockId) (off : Int64)
    (len : BitVec IntKind.u64.bits) (blk : Block)
    (_ : SymState) (remaining : Nat) (s : SymState) : Prop :=
  ∃ i ≤ len.toNat, remaining = len.toNat - i ∧
    (∀ x, s.mem.blocks x = mem0.blocks x) ∧ s.os = os0 ∧ s.stack = [] ∧
    s.regs = [("last", .ptr b (Int64.ofInt (off.toInt + (len.toNat : Int))), cu8PtrTy),
              ("len", .int .u64 len, sizeTy),
              ("value", .ptr b (Int64.ofInt (off.toInt + (i : Int))), cu8PtrTy)] ∧
    ∀ j < i, ∃ c : UInt8, blk.bytes (off.toInt.toNat + j) = .byte c ∧ isValidHdValByte c = true

private def hdValConfig (mem0 : Mem) (os0 : OSState) (b : BlockId) (off : Int64)
    (len : BitVec IntKind.u64.bits) (blk : Block) : AnnConfig where
  loops := fun _ => some ⟨hdValInv mem0 os0 b off len blk, ptrSpanMeasure "value" "last"⟩

private theorem hdVal_loop_vc (prog : Prog) (specs : SpecEnv prog strict Libc.ExtStep)
    (mem0 mCur : Mem) (hblks0 : ∀ x, mCur.blocks x = mem0.blocks x) (os0 : OSState) (b : BlockId) (off : Int64)
    (len : BitVec IntKind.u64.bits) (uLen : UInt64) (huLen : uLen.toNat = len.toNat)
    (blk blk10 : Block) (b0 bl : UInt8)
    (hlook10 : (prog.fnStatics "nghttp3_check_header_value" ++ prog.globalEnv).lookup "VALID_HD_VALUE_CHARS" = some (10, i8TblTy))
    (hszU8 : sizeofTy prog.tags (.const_ u8sTy) = 1)
    (hszI8 : sizeofTy prog.tags (.const_ i8sTy) = 1)
    (hb : mem0.blocks b = some blk)
    (hbd : Mem.inBounds blk off len.toNat = true)
    (hinit : ∀ j < len.toNat, ∃ c : UInt8, blk.bytes (off.toInt.toNat + j) = .byte c)
    (hlen_pos : 0 < len.toNat)
    (hb0 : blk.bytes off.toInt.toNat = .byte b0)
    (hbl : blk.bytes (off.toInt.toNat + (len.toNat - 1)) = .byte bl)
    (hws0 : b0 ≠ 32 ∧ b0 ≠ 9)
    (hwsl : bl ≠ 32 ∧ bl ≠ 9)
    (h10 : mem0.blocks 10 = some blk10)
    (h10sz : blk10.size = 256)
    (htbl10 : ∀ c : BitVec 8,
      readVal prog.tags mem0 10 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
        some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validHdValByte c.toNat).toNat))) :
    let cfg := hdValConfig mem0 os0 b off len blk
    let s0 : SymState :=
      { regs := [("last", .undef, cu8PtrTy), ("len", .int .u64 len, sizeTy), ("value", .ptr b off, cu8PtrTy)],
        mem := mCur, os := os0 }
    let baseEnv := prog.fnStatics "nghttp3_check_header_value" ++ prog.globalEnv
    let assignStmt := AnnStmt.expr (.assign .eq (.var "last") (.binary .add (.var "value") (.var "len")))
    let loopStmt := annotateCStmt cfg
      (CStmt.forStmt none
        (some (.binary .ne (.var "value") (.var "last")))
        (some (.incDec .preInc (.var "value")))
        (.block [.ifStmt (.unary .logNot ((CExpr.var "VALID_HD_VALUE_CHARS").index (CExpr.var "value").deref))
          (.block [.returnStmt (some (.lit 0))]) none]))
    let retStmt := AnnStmt.returnStmt (some (.lit 1))
    vcStmtListGen true prog strict specs.toContracts baseEnv (.int .i32)
      { normal := fun s' => (∃ v : BitVec IntKind.i32.bits, Val.undef = .int .i32 v ∧
          CheckHdValPost mem0 (.ptr b off) uLen (i32Of v)) ∧
          ∀ x, (s'.exitBlock 2 0).exitFn.blocks x = mem0.blocks x
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' _ => (∃ v : BitVec IntKind.i32.bits, rv = .int .i32 v ∧
          CheckHdValPost mem0 (.ptr b off) uLen (i32Of v)) ∧
          ∀ x, m'.blocks x = mem0.blocks x }
      s0 [assignStmt, loopStmt, retStmt] := by
  intro cfg s0 baseEnv assignStmt loopStmt retStmt
  have hbd' := inBounds_iff.mp hbd
  have hlen_lt63 : off.toInt + (len.toNat : Int) < 2 ^ 63 := by
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hlast_off : (Int64.ofInt (off.toInt + (len.toNat : Int))).toInt = off.toInt + (len.toNat : Int) :=
    int64_ofInt_toInt (by omega) hlen_lt63
  have hmem_read : ∀ (m1 : Mem), (∀ x, m1.blocks x = mem0.blocks x) →
      ∀ b' o' ty, readVal prog.tags m1 b' o' ty = readVal prog.tags mem0 b' o' ty := by
    intro m1 heq b' o' ty; unfold readVal
    cases ty.unqual <;> simp only [bind, Option.bind, Mem.readBytes, heq]
  have hadd_last : evalPtrAdd strict prog.tags mCur (.ptr b off) (.const_ u8sTy) (len.toNat : Int) =
      some (.ptr b (Int64.ofInt (off.toInt + (len.toNat : Int)))) :=
    evalPtrAdd_byte hszU8 ((hblks0 b).trans hb) (by omega) (by omega)
  dsimp only [assignStmt, loopStmt, retStmt, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, cfg, hdValConfig, s0]
  rw [vcStmtListGen_cons_mk]
  iterate 8 vc_unfold
  simp only [applyBinary, CTy.isPtr, CTy.unqual, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte, valAsInt?, IntKind.signed, hadd_last, Option.map]
  iterate 3 vc_unfold
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun _ h => ?_⟩
  subst h
  refine ⟨?_, ?_⟩
  · -- Loop entry: i = 0
    refine ⟨0, Nat.zero_le _, ?_, hblks0, rfl, rfl, by simp, fun _ hj => by omega⟩
    unfold ptrSpanMeasure
    change ((Int64.ofInt (off.toInt + (len.toNat : Int))).toInt - off.toInt).toNat = len.toNat - 0
    rw [hlast_off]; omega
  · -- Loop body & exit
    rintro _ s ⟨i, hilen, rfl, hsmem, hsos, hsstk, hsregs, hdone⟩
    cases s with | mk regs stk smem sos =>
    dsimp only at hsmem hsos hsstk hsregs
    subst sos stk regs
    have hi_off : (Int64.ofInt (off.toInt + (i : Int))).toInt = off.toInt + (i : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    iterate 5 vc_unfold
    by_cases hilt : i < len.toNat
    · have heq_off : (Int64.ofInt (off.toInt + (i : Int)) == Int64.ofInt (off.toInt + (len.toNat : Int))) = false :=
        beq_false_of_ne (fun h => by have := congrArg Int64.toInt h; rw [hi_off, hlast_off] at this; omega)
      simp only [heq_off, Bool.not_false, ↓reduceIte]
      refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
      obtain ⟨c, hc⟩ := hinit i hilt
      have hread_c := readVal_u8s_at (tags := prog.tags) ((hsmem b).trans hb) hbd'.1 (by omega) hc
      have hclt : c.toNat < 256 := c.toBitVec.isLt
      have hc_nat : (BitVec.ofNat IntKind.u8.bits c.toNat).toNat = c.toNat := Nat.mod_eq_of_lt hclt
      have hadd10 : evalPtrAdd strict prog.tags smem (.ptr 10 0) (.const_ i8sTy)
            ((BitVec.ofNat IntKind.u8.bits c.toNat).toNat : Int) =
          some (.ptr 10 (Int64.ofInt ((BitVec.ofNat IntKind.u8.bits c.toNat).toNat : Int))) := by
        have h := evalPtrAdd_byte (k := ((BitVec.ofNat IntKind.u8.bits c.toNat).toNat : Int))
          hszI8 ((hsmem 10).trans h10) (by rw [show (0 : Int64).toInt = 0 from rfl]; omega)
          (by rw [show (0 : Int64).toInt = 0 from rfl, h10sz, hc_nat]; omega)
        simpa [show (0 : Int64).toInt = 0 from rfl, Int.zero_add] using h
      have hread10 : readVal prog.tags smem 10
            (Int64.ofInt ((BitVec.ofNat IntKind.u8.bits c.toNat).toNat : Int)) (.const_ i8sTy) =
          some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validHdValByte c.toNat).toNat)) := by
        rw [hmem_read smem hsmem, hc_nat]
        have h := htbl10 (BitVec.ofNat 8 c.toNat)
        have hnat8 : (BitVec.ofNat 8 c.toNat).toNat = c.toNat := Nat.mod_eq_of_lt hclt
        rw [hnat8] at h
        exact h
      rw [hlook10]; dsimp only [vcReadBaseVar, bindingFn?]
      iterate 4 vc_unfold
      refine ⟨⟨blk, (hsmem b).trans hb⟩, ?_⟩
      rw [hread_c]; dsimp only
      simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte]
      rw [hadd10]; dsimp only
      refine ⟨trivial, ⟨blk10, (hsmem 10).trans h10⟩, ?_⟩
      rw [hread10]; dsimp only
      have hvalid_eq := validHdValByte_ne_zero_iff c
      by_cases hok : isValidHdValByte c = true
      · have hv1 : validHdValByte c.toNat = 1 := by
          rcases validHdValByte_vals c.toNat hclt with h0 | h1
          · rw [h0] at hvalid_eq; rw [hok] at hvalid_eq; cases hvalid_eq
          · exact h1
        have hadd1 : evalPtrAdd strict prog.tags smem
            (.ptr b (Int64.ofInt (off.toInt + (i : Int)))) (.const_ u8sTy) 1 =
            some (.ptr b (Int64.ofInt (off.toInt + ((i + 1 : Nat) : Int)))) := by
          have h := evalPtrAdd_byte (k := 1) hszU8 ((hsmem b).trans hb) (by rw [hi_off]; omega) (by rw [hi_off]; omega)
          rw [hi_off] at h
          have heq : off.toInt + (i : Int) + 1 = off.toInt + ((i + 1 : Nat) : Int) := by omega
          rw [heq] at h; exact h
        rw [hv1]; vc_unfold
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        iterate 4 vc_unfold
        simp only [applyBinary, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte,
          valAsInt?, IntKind.signed, Option.map]
        rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hadd1]
        dsimp only [vcPureCast?, castVal, CTy.unqual, CTy.isPtr, CTy.isVoid]
        refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
        subst hoff'
        have hi1_off : (Int64.ofInt (off.toInt + ((i + 1 : Nat) : Int))).toInt =
            off.toInt + ((i + 1 : Nat) : Int) := int64_ofInt_toInt (by omega) (by omega)
        have hmeas : ptrSpanMeasure "value" "last"
            { regs := [("last", .ptr b (Int64.ofInt (off.toInt + (len.toNat : Int))), cu8PtrTy),
                       ("len", .int .u64 len, sizeTy),
                       ("value", .ptr b (Int64.ofInt (off.toInt + ((i + 1 : Nat) : Int))), cu8PtrTy)],
              mem := smem, os := os0 } = len.toNat - (i + 1) := by
          unfold ptrSpanMeasure
          change ((Int64.ofInt (off.toInt + (len.toNat : Int))).toInt -
            (Int64.ofInt (off.toInt + ((i + 1 : Nat) : Int))).toInt).toNat = len.toNat - (i + 1)
          rw [hlast_off, hi1_off]; omega
        rw [hmeas]
        refine ⟨by omega, i + 1, hilt, rfl, hsmem, rfl, rfl, rfl, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; exact ⟨c, hc, hok⟩
        · exact hdone j (by omega)
      · have hokf : isValidHdValByte c = false := Bool.eq_false_iff.mpr hok
        have hv0 : validHdValByte c.toNat = 0 := by
          rcases validHdValByte_vals c.toNat hclt with h0 | h1
          · exact h0
          · rw [h1] at hvalid_eq; rw [hokf] at hvalid_eq; cases hvalid_eq
        rw [hv0]; vc_unfold
        refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
        iterate 6 vc_unfold
        refine ⟨⟨0, rfl, ?_⟩, hsmem⟩
        refine ⟨fun hlen0 => by omega, fun b' off' blk' hp' hb' _ => ?_⟩
        injection hp' with hbeq hoffeq; subst hbeq hoffeq
        rw [hb] at hb'; injection hb' with hblkeq; subst hblkeq
        refine ⟨Or.inl rfl, ⟨(fun h => absurd h (by decide)), fun ⟨_, _, _, _, _, _, _, _, hall⟩ => ?_⟩⟩
        obtain ⟨c', hc', hvalid'⟩ := hall i (by omega)
        rw [hc] at hc'; injection hc' with hceq; subst hceq
        rw [hokf] at hvalid'; cases hvalid'
    · -- Loop exit: i = len.toNat → return 1
      have hieq : i = len.toNat := by omega
      subst hieq
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      iterate 6 vc_unfold
      refine ⟨⟨1, rfl, ?_⟩, hsmem⟩
      refine ⟨fun hlen0 => by omega, fun b' off' blk' hp' hb' _ => ?_⟩
      injection hp' with hbeq hoffeq; subst hbeq hoffeq
      rw [hb] at hb'; injection hb' with hblkeq; subst hblkeq
      refine ⟨Or.inr rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
      rw [huLen]; exact ⟨b0, bl, hb0, hbl, hws0.1, hws0.2, hwsl.1, hwsl.2, hdone⟩

set_option maxHeartbeats 400000 in
theorem check_header_value_body (prog : Prog) (mem : Mem) (os0 : OSState)
    (value : Val) (len : BitVec IntKind.u64.bits) (uLen : UInt64)
    (huLen : uLen.toNat = len.toNat) (blk10 : Block)
    (hpre : ReadableOrEmpty mem value uLen)
    (hfWs : prog.fns "is_ws" = some httpTU_fn_is_ws)
    (hpWs : prog.fnProtos "is_ws" = some (.int .i32, [u8sTy], false))
    (hlookWs : (prog.fnStatics "nghttp3_check_header_value" ++ prog.globalEnv).lookup "is_ws" = none)
    (hlook10 : (prog.fnStatics "nghttp3_check_header_value" ++ prog.globalEnv).lookup "VALID_HD_VALUE_CHARS" = some (10, i8TblTy))
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none)
    (hszU8 : sizeofTy prog.tags (.const_ u8sTy) = 1)
    (hszI8 : sizeofTy prog.tags (.const_ i8sTy) = 1)
    (h10 : mem.blocks 10 = some blk10)
    (h10sz : blk10.size = 256)
    (htbl10 : ∀ c : BitVec 8,
      readVal prog.tags mem 10 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
        some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validHdValByte c.toNat).toNat))) :
    ∃ cfg : AnnConfig,
      vcFn prog strict
        (SpecEnv.insert (isWsCallSpec prog hfWs) (SpecEnv.empty prog strict Libc.ExtStep))
        httpTU_fn_nghttp3_check_header_value
        (annotateCStmt cfg httpTU_fn_nghttp3_check_header_value.body)
        (fun m os args => m = mem ∧ os = os0 ∧ args = [value, .int .u64 len])
        (fun m _ _ rv m' _ => (∃ v : BitVec IntKind.i32.bits, rv = .int .i32 v ∧
          CheckHdValPost m value uLen (i32Of v)) ∧
          ∀ x, m'.blocks x = m.blocks x) := by
  let specs := SpecEnv.insert (isWsCallSpec prog hfWs) (SpecEnv.empty prog strict Libc.ExtStep)
  have hcoerce_u8 : ∀ (m1 : Mem) (c : BitVec IntKind.u8.bits),
      coerceCallArgs m1 [u8sTy] false [(.int .u8 c, .int .u8)] = some [.int .u8 c] := by
    intro m1 c; unfold coerceCallArgs
    simp [castVal, ofIntCast, CTy.unqual, CTy.intKind?, CTy.isVoid, IntKind.signed]
  have hmem_eq_read : ∀ (m1 m2 : Mem), (∀ x, m2.blocks x = m1.blocks x) →
      ∀ b off ty, readVal prog.tags m2 b off ty = readVal prog.tags m1 b off ty := by
    intro m1 m2 heq b off ty
    unfold readVal
    cases ty.unqual <;> simp only [bind, Option.bind, Mem.readBytes, heq]
  have hmem_eq_ptrAdd : ∀ (m1 m2 : Mem), (∀ x, m2.blocks x = m1.blocks x) →
      ∀ p el k, evalPtrAdd strict prog.tags m2 p el k = evalPtrAdd strict prog.tags m1 p el k := by
    intro m1 m2 heq p el k
    unfold evalPtrAdd
    cases p <;> simp only [heq]
  let swBody : AnnStmt := .block [
    .caseStmt 0 .nop, .returnStmt (some (.lit 1)), .caseStmt 1 .nop,
    .ifStmt ((CExpr.var "is_ws").call [(CExpr.var "value").deref]) (.block [.returnStmt (some (.lit 0))]) none,
    .breakStmt, .defaultStmt .nop,
    .ifStmt (((CExpr.var "is_ws").call [(CExpr.var "value").deref]).logOr
      ((CExpr.var "is_ws").call [(CExpr.binary .sub (.binary .add (.var "value") (.var "len")) (.lit 1)).paren.deref]))
      (.block [.returnStmt (some (.lit 0))]) none]
  by_cases hlen0 : len.toNat = 0
  · refine ⟨{}, ?_⟩
    rintro m os args _ _ ⟨hm, hos, hargs⟩
    subst m os args
    dsimp only [httpTU_fn_nghttp3_check_header_value, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons, List.length_nil,
      List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    iterate 5 vc_unfold
    refine ⟨sizeof_ptr_lt _ _, alignof_ptr_pos _ _, .u64, (len.toNat : Int), by simp, ?_⟩
    simp only [hlen0, Int.ofNat_zero]
    have hhit : AnnStmt.findSwitchAnnTarget (0 : Int) swBody =
        some (.block [.nop, .returnStmt (some (.lit 1)), .caseStmt 1 .nop,
          .ifStmt ((CExpr.var "is_ws").call [(CExpr.var "value").deref]) (.block [.returnStmt (some (.lit 0))]) none,
          .breakStmt, .defaultStmt .nop,
          .ifStmt (((CExpr.var "is_ws").call [(CExpr.var "value").deref]).logOr
            ((CExpr.var "is_ws").call [(CExpr.binary .sub (.binary .add (.var "value") (.var "len")) (.lit 1)).paren.deref]))
            (.block [.returnStmt (some (.lit 0))]) none]) := rfl
    dsimp only [swBody] at hhit
    rw [hhit]; dsimp only [vcSwitchCont]
    refine ⟨rfl, ?_⟩
    iterate 7 vc_unfold
    exact ⟨1, rfl, fun _ => rfl, fun _ _ _ _ _ hgt => by omega⟩
  · have hrd : Readable mem value len.toNat := by
      rcases hpre with h0 | hr
      · omega
      · rw [huLen] at hr; exact hr
    obtain ⟨b, off, blk, rfl, hb, hbd, hinit⟩ := hrd
    have hbd' := inBounds_iff.mp hbd
    have hlen_lt63 : off.toInt + (len.toNat : Int) < 2 ^ 63 := by
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hlast_off : (Int64.ofInt (off.toInt + (len.toNat : Int))).toInt = off.toInt + (len.toNat : Int) :=
      int64_ofInt_toInt (by omega) hlen_lt63
    obtain ⟨b0, hb0⟩ := hinit 0 (Nat.pos_of_ne_zero hlen0)
    have hb0' : blk.bytes off.toInt.toNat = .byte b0 := by simpa [Nat.add_zero] using hb0
    have hread0 : readVal prog.tags mem b off (.const_ u8sTy) =
        some (.int .u8 (BitVec.ofNat IntKind.u8.bits b0.toNat)) := by
      have h := readVal_u8s_at (tags := prog.tags) hb hbd'.1 (by omega) hb0
      have hoff0 := int64_add_zero hbd'.1 (by have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega)
      simpa [hoff0] using h
    have hb0_nat : (BitVec.ofNat IntKind.u8.bits b0.toNat).toNat = b0.toNat := Nat.mod_eq_of_lt b0.toBitVec.isLt
    let cfg := hdValConfig mem os0 b off len blk
    refine ⟨cfg, ?_⟩
    rintro m os args _ _ ⟨hm, hos, hargs⟩
    subst m os args
    dsimp only [httpTU_fn_nghttp3_check_header_value, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, cfg, hdValConfig, fnEntryState, fnEntryPost, List.length_cons, List.length_nil,
      List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    generalize hassignStmt :
      AnnStmt.expr (.assign .eq (.var "last") (.binary .add (.var "value") (.var "len"))) = assignStmt
    generalize hloopStmt :
      AnnStmt.forLoop none (some (.binary .ne (.var "value") (.var "last")))
        (some (.incDec .preInc (.var "value")))
        (.block [.ifStmt (.unary .logNot ((CExpr.var "VALID_HD_VALUE_CHARS").index (CExpr.var "value").deref))
          (.block [.returnStmt (some (.lit 0))]) none])
        (hdValInv mem os0 b off len blk) (ptrSpanMeasure "value" "last") = loopStmt
    iterate 5 vc_unfold
    refine ⟨sizeof_ptr_lt _ _, alignof_ptr_pos _ _, .u64, (len.toNat : Int), by simp, ?_⟩
    by_cases hlen1 : len.toNat = 1
    · -- case 1: len = 1
      have hhit : AnnStmt.findSwitchAnnTarget (len.toNat : Int) swBody =
          some (.block [.nop,
            .ifStmt ((CExpr.var "is_ws").call [(CExpr.var "value").deref]) (.block [.returnStmt (some (.lit 0))]) none,
            .breakStmt, .defaultStmt .nop,
            .ifStmt (((CExpr.var "is_ws").call [(CExpr.var "value").deref]).logOr
              ((CExpr.var "is_ws").call [(CExpr.binary .sub (.binary .add (.var "value") (.var "len")) (.lit 1)).paren.deref]))
              (.block [.returnStmt (some (.lit 0))]) none]) := by
        rw [hlen1]; rfl
      dsimp only [swBody] at hhit
      rw [hhit]; dsimp only [vcSwitchCont]
      refine ⟨by rw [hlen1]; rfl, ?_⟩
      iterate 9 vc_unfold
      rw [hlookWs]; dsimp only
      rw [henum _ (by decide)]; dsimp only
      rw [hpWs]; dsimp only
      rw [isWs_spec_eq prog hfWs]
      dsimp only
      simp only [CTy.unqual, List.map, true_and]
      refine ⟨⟨blk, hb⟩, ?_⟩
      rw [hread0]; dsimp only
      rw [hcoerce_u8]; dsimp only
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro rv m' os' ⟨c', hc', rfl, hblks', _, hos'⟩
      subst os'
      injection hc' with hc'1; injection hc'1 with _ hc'2; cases hc'2
      rw [hb0_nat]
      by_cases hws : b0.toNat = 32 ∨ b0.toNat = 9
      · simp only [hws, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
        iterate 6 vc_unfold
        refine ⟨⟨0, rfl, ?_⟩, hblks'⟩
        refine ⟨fun h0 => by omega, fun b' off' blk' hp' hb' _ => ?_⟩
        injection hp' with hbeq hoffeq; subst hbeq hoffeq
        rw [hb] at hb'; injection hb' with hblkeq; subst hblkeq
        refine ⟨Or.inl rfl, ⟨(fun h => absurd h (by decide)), fun ⟨b0', _, hb0'', _, hne32, hne9, _, _, _⟩ => ?_⟩⟩
        rw [hb0'] at hb0''; injection hb0'' with hbeq0; subst hbeq0
        rcases hws with h32 | h9
        · exact False.elim (hne32 (by apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h32))
        · exact False.elim (hne9 (by apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h9))
      · simp only [hws, ↓reduceIte]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        iterate 4 vc_unfold
        rw [← hassignStmt, ← hloopStmt]
        have hws0 : b0 ≠ 32 ∧ b0 ≠ 9 :=
          ⟨fun h => hws (Or.inl (by rw [h]; rfl)), fun h => hws (Or.inr (by rw [h]; rfl))⟩
        have hbl : blk.bytes (off.toInt.toNat + (len.toNat - 1)) = .byte b0 := by
          rw [hlen1]; simpa using hb0'
        have hloop := hdVal_loop_vc prog specs mem m' hblks' os0 b off len uLen huLen blk blk10 b0 b0
          hlook10 hszU8 hszI8 hb hbd hinit (by omega) hb0' hbl hws0 hws0 h10 h10sz htbl10
        rw [vcStmtListGen_cons_mk] at hloop
        dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, hdValConfig,
          AnnStmt.annHasLabelList, Bool.or_false] at hloop
        exact hloop
    · -- default: len ≥ 2
      have hne0 : ((len.toNat : Int) == 0) = false := beq_false_of_ne (by omega)
      have hne1 : ((len.toNat : Int) == 1) = false := beq_false_of_ne (by omega)
      have hhit : AnnStmt.findSwitchAnnTarget (len.toNat : Int) swBody =
          some (.block [.nop,
            .ifStmt (((CExpr.var "is_ws").call [(CExpr.var "value").deref]).logOr
              ((CExpr.var "is_ws").call [(CExpr.binary .sub (.binary .add (.var "value") (.var "len")) (.lit 1)).paren.deref]))
              (.block [.returnStmt (some (.lit 0))]) none]) := by
        dsimp only [swBody]
        rw [findSwitch_block, findSwitch_case_ne _ _ _ hne0, findSwitch_return,
          findSwitch_case_ne _ _ _ hne1, findSwitch_if_block_return, findSwitch_break,
          findSwitch_default_false, findSwitch_if_block_return, findSwitch_nil,
          findSwitch_case_true, findSwitch_return, findSwitch_case_true,
          findSwitch_if_block_return, findSwitch_break, findSwitch_default_true]
        rfl
      have hsem : Sem.findSwitchTarget (len.toNat : Int) swBody.erase =
          some (AnnStmt.erase (.block [.nop,
            .ifStmt (((CExpr.var "is_ws").call [(CExpr.var "value").deref]).logOr
              ((CExpr.var "is_ws").call [(CExpr.binary .sub (.binary .add (.var "value") (.var "len")) (.lit 1)).paren.deref]))
              (.block [.returnStmt (some (.lit 0))]) none])) := by
        have h1 := AnnStmt.findSwitchAnnTarget_erase (len.toNat : Int) swBody
        rw [hhit] at h1; exact h1
      dsimp only [swBody] at hhit
      rw [hhit]; dsimp only [vcSwitchCont]
      refine ⟨hsem, ?_⟩
      iterate 4 vc_unfold
      rw [hlookWs]; dsimp only
      rw [henum _ (by decide)]; dsimp only
      rw [hpWs]; dsimp only
      rw [isWs_spec_eq prog hfWs]
      dsimp only
      simp only [CTy.unqual, List.map, true_and]
      refine ⟨⟨blk, hb⟩, ?_⟩
      rw [hread0]; dsimp only
      rw [hcoerce_u8]; dsimp only
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro rv m' os' ⟨c', hc', rfl, hblks', _, hos'⟩
      subst os'
      injection hc' with hc'1; injection hc'1 with _ hc'2; cases hc'2
      rw [hb0_nat]
      by_cases hws0 : b0.toNat = 32 ∨ b0.toNat = 9
      · simp only [hws0, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
        refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
        iterate 6 vc_unfold
        refine ⟨⟨0, rfl, ?_⟩, hblks'⟩
        refine ⟨fun h0 => by omega, fun b' off' blk' hp' hb' _ => ?_⟩
        injection hp' with hbeq hoffeq; subst hbeq hoffeq
        rw [hb] at hb'; injection hb' with hblkeq; subst hblkeq
        refine ⟨Or.inl rfl, ⟨(fun h => absurd h (by decide)), fun ⟨b0', _, hb0'', _, hne32, hne9, _, _, _⟩ => ?_⟩⟩
        rw [hb0'] at hb0''; injection hb0'' with hbeq0; subst hbeq0
        rcases hws0 with h32 | h9
        · exact False.elim (hne32 (by apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h32))
        · exact False.elim (hne9 (by apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h9))
      · simp only [hws0, ↓reduceIte]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        obtain ⟨bl, hbl⟩ := hinit (len.toNat - 1) (by omega)
        have hbl_nat : (BitVec.ofNat IntKind.u8.bits bl.toNat).toNat = bl.toNat := Nat.mod_eq_of_lt bl.toBitVec.isLt
        have hadd_end : evalPtrAdd strict prog.tags m' (.ptr b off) (.const_ u8sTy) (len.toNat : Int) =
            some (.ptr b (Int64.ofInt (off.toInt + (len.toNat : Int)))) :=
          (hmem_eq_ptrAdd mem m' hblks' _ _ _).trans (evalPtrAdd_byte hszU8 hb (by omega) (by omega))
        have hsub1 : evalPtrAdd strict prog.tags m'
            (.ptr b (Int64.ofInt (off.toInt + (len.toNat : Int)))) (.const_ u8sTy) (-1 : Int) =
            some (.ptr b (Int64.ofInt (off.toInt + ((len.toNat - 1 : Nat) : Int)))) := by
          rw [hmem_eq_ptrAdd mem m' hblks']
          have h := evalPtrAdd_byte (k := (-1 : Int)) hszU8 hb
            (by rw [hlast_off]; omega) (by rw [hlast_off]; omega)
          rw [hlast_off] at h
          have heq : off.toInt + (len.toNat : Int) + -1 = off.toInt + ((len.toNat - 1 : Nat) : Int) := by omega
          rw [heq] at h; exact h
        have hread_bl : readVal prog.tags m' b (Int64.ofInt (off.toInt + ((len.toNat - 1 : Nat) : Int))) (.const_ u8sTy) =
            some (.int .u8 (BitVec.ofNat IntKind.u8.bits bl.toNat)) :=
          (hmem_eq_read mem m' hblks' _ _ _).trans (readVal_u8s_at (tags := prog.tags) hb hbd'.1 (by omega) hbl)
        iterate 3 vc_unfold
        simp only [vcBinary, applyBinary, CTy.isPtr, CTy.unqual, isFnCTy, Bool.true_or,
          Bool.false_eq_true, ↓reduceIte, valAsInt?, IntKind.signed, hadd_end, Option.map]
        have hneg1 : -(BitVec.ofInt IntKind.i32.bits 1).toInt = (-1 : Int) := rfl
        rw [hneg1, hsub1]; dsimp only
        refine ⟨rfl, ⟨blk, (hblks' b).trans hb⟩, ?_⟩
        rw [hread_bl]; dsimp only [CTy.decay, CTy.unqual]
        rw [hcoerce_u8]; dsimp only
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro rv2 m2 os2 ⟨c2, hc2, rfl, hblks2, _, hos2⟩
        subst os2
        injection hc2 with hc21; injection hc21 with _ hc22; cases hc22
        have hblks20 : ∀ x, m2.blocks x = mem.blocks x := fun x => (hblks2 x).trans (hblks' x)
        rw [hbl_nat]
        by_cases hwsl : bl.toNat = 32 ∨ bl.toNat = 9
        · simp only [hwsl, ↓reduceIte, vcBranch, vcTruthy]
          refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
          refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
          refine ⟨⟨0, rfl, ?_⟩, hblks20⟩
          refine ⟨fun h0 => by omega, fun b' off' blk' hp' hb' _ => ?_⟩
          injection hp' with hbeq hoffeq; subst hbeq hoffeq
          rw [hb] at hb'; injection hb' with hblkeq; subst hblkeq
          refine ⟨Or.inl rfl, ⟨(fun h => absurd h (by decide)), fun ⟨_, bl', _, hbl'', _, _, hne32, hne9, _⟩ => ?_⟩⟩
          rw [huLen, hbl] at hbl''; injection hbl'' with hbeql; subst hbeql
          rcases hwsl with h32 | h9
          · exact False.elim (hne32 (by apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h32))
          · exact False.elim (hne9 (by apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h9))
        · simp only [hwsl, ↓reduceIte, vcBranch, vcTruthy]
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [← hassignStmt, ← hloopStmt]
          have hws0' : b0 ≠ 32 ∧ b0 ≠ 9 :=
            ⟨fun h => hws0 (Or.inl (by rw [h]; rfl)), fun h => hws0 (Or.inr (by rw [h]; rfl))⟩
          have hwsl' : bl ≠ 32 ∧ bl ≠ 9 :=
            ⟨fun h => hwsl (Or.inl (by rw [h]; rfl)), fun h => hwsl (Or.inr (by rw [h]; rfl))⟩
          have hloop := hdVal_loop_vc prog specs mem m2 hblks20 os0 b off len uLen huLen blk blk10 b0 bl
            hlook10 hszU8 hszI8 hb hbd hinit (by omega) hb0' hbl hws0' hwsl' h10 h10sz htbl10
          rw [vcStmtListGen_cons_mk] at hloop
          dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, hdValConfig,
            AnnStmt.annHasLabelList, Bool.or_false] at hloop
          exact hloop

/-! ## 4. Public API Integration (`http_calls`) -/

private theorem pri_read_u32_of_nat {tags : TypeEnv} {m : Mem} {p : Val} {v : Nat}
    (hfl : fieldLayout? tags (.const_ priTy) "urgency" = some (0, u32sTy))
    (hr : readNatField? tags m p "nghttp3_pri" "urgency" = some v) :
    ∃ b off blk, ∃ bv : BitVec 32, p = .ptr b off ∧ m.blocks b = some blk ∧
      readVal tags m b (Int64.ofInt (off.toInt + (0 : Nat))) u32sTy = some (.int .u32 bv) ∧
      bv.toNat = v := by
  have hflS : fieldLayout? tags (.structTy "nghttp3_pri") "urgency" = some (0, u32sTy) := by
    simpa [fieldLayout?, CTy.unqual, priTy] using hfl
  unfold readNatField? at hr
  cases hrf : readField? tags m p "nghttp3_pri" "urgency" with
  | none => simp [hrf] at hr
  | some val =>
    rw [hrf] at hr; dsimp only [bind, Option.bind] at hr
    cases p with
    | ptr b off =>
      unfold readField? at hrf; simp only [hflS, bind, Option.bind] at hrf
      cases val with
      | «int» k bv =>
        have hblk : ∃ blk, m.blocks b = some blk := by
          unfold readVal at hrf; simp only [CTy.unqual, CTy.intKind?, bind, Option.bind] at hrf
          cases hb : m.blocks b with | none => simp [hb] at hrf | some blk => exact ⟨blk, rfl⟩
        obtain ⟨blk, hblk⟩ := hblk
        have hk : k = .u32 := by
          unfold readVal at hrf
          simp only [CTy.unqual, CTy.intKind?, bind, Option.bind_eq_some_iff, hblk, pure, Pure.pure,
            Option.some.injEq] at hrf
          rcases hrf with ⟨_, h1, _, _, _, _, _, _, _, _, heq⟩
          cases h1; cases heq; rfl
        subst hk
        simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
        exact ⟨b, off, blk, bv, rfl, hblk, hrf, hr⟩
      | _ => simp at hr
    | _ => unfold readField? at hrf; cases hrf

private theorem pri_read_u8_of_nat {tags : TypeEnv} {m : Mem} {p : Val} {v : Nat}
    (hfl : fieldLayout? tags (.const_ priTy) "inc" = some (4, u8sTy))
    (hr : readNatField? tags m p "nghttp3_pri" "inc" = some v) :
    ∃ b off blk, ∃ bv : BitVec 8, p = .ptr b off ∧ m.blocks b = some blk ∧
      readVal tags m b (Int64.ofInt (off.toInt + (4 : Nat))) u8sTy = some (.int .u8 bv) ∧
      bv.toNat = v := by
  have hflS : fieldLayout? tags (.structTy "nghttp3_pri") "inc" = some (4, u8sTy) := by
    simpa [fieldLayout?, CTy.unqual, priTy] using hfl
  unfold readNatField? at hr
  cases hrf : readField? tags m p "nghttp3_pri" "inc" with
  | none => simp [hrf] at hr
  | some val =>
    rw [hrf] at hr; dsimp only [bind, Option.bind] at hr
    cases p with
    | ptr b off =>
      unfold readField? at hrf; simp only [hflS, bind, Option.bind] at hrf
      cases val with
      | «int» k bv =>
        have hblk : ∃ blk, m.blocks b = some blk := by
          unfold readVal at hrf; simp only [CTy.unqual, CTy.intKind?, bind, Option.bind] at hrf
          cases hb : m.blocks b with | none => simp [hb] at hrf | some blk => exact ⟨blk, rfl⟩
        obtain ⟨blk, hblk⟩ := hblk
        have hk : k = .u8 := by
          unfold readVal at hrf
          simp only [CTy.unqual, CTy.intKind?, bind, Option.bind_eq_some_iff, hblk, pure, Pure.pure,
            Option.some.injEq] at hrf
          rcases hrf with ⟨_, h1, _, _, _, _, _, _, _, _, heq⟩
          cases h1; cases heq; rfl
        subst hk
        simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
        exact ⟨b, off, blk, bv, rfl, hblk, hrf, hr⟩
      | _ => simp at hr
    | _ => unfold readField? at hrf; cases hrf

private theorem pri_eq_body_early (prog : Prog)
    (hflU : fieldLayout? prog.tags (.const_ priTy) "urgency" = some (0, u32sTy))
    (hflI : fieldLayout? prog.tags (.const_ priTy) "inc" = some (4, u8sTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) httpTU_fn_nghttp3_pri_eq
      (annotateCStmt {} httpTU_fn_nghttp3_pri_eq.body)
      (fun m _ args => ∃ ba oa blka bb ob blkb ua ub ia ib,
        args = [.ptr ba oa, .ptr bb ob] ∧
        m.blocks ba = some blka ∧ m.blocks bb = some blkb ∧
        readVal prog.tags m ba (Int64.ofInt (oa.toInt + (0 : Nat))) u32sTy = some (.int .u32 ua) ∧
        readVal prog.tags m bb (Int64.ofInt (ob.toInt + (0 : Nat))) u32sTy = some (.int .u32 ub) ∧
        readVal prog.tags m ba (Int64.ofInt (oa.toInt + (4 : Nat))) u8sTy = some (.int .u8 ia) ∧
        readVal prog.tags m bb (Int64.ofInt (ob.toInt + (4 : Nat))) u8sTy = some (.int .u8 ib))
      (fun m os args rv m' os' => ∃ ba oa blka bb ob blkb ua ub ia ib,
        args = [.ptr ba oa, .ptr bb ob] ∧
        m.blocks ba = some blka ∧ m.blocks bb = some blkb ∧
        readVal prog.tags m ba (Int64.ofInt (oa.toInt + (0 : Nat))) u32sTy = some (.int .u32 ua) ∧
        readVal prog.tags m bb (Int64.ofInt (ob.toInt + (0 : Nat))) u32sTy = some (.int .u32 ub) ∧
        readVal prog.tags m ba (Int64.ofInt (oa.toInt + (4 : Nat))) u8sTy = some (.int .u8 ia) ∧
        readVal prog.tags m bb (Int64.ofInt (ob.toInt + (4 : Nat))) u8sTy = some (.int .u8 ib) ∧
        rv = .int .i32 (if ua = ub ∧ ia = ib then 1 else 0) ∧ (∀ x, m'.blocks x = m.blocks x) ∧ os' = os) := by
  rintro m os args _ _ ⟨ba, oa, blka, bb, ob, blkb, ua, ub, ia, ib, rfl, hba, hbb, hua, hub, hia, hib⟩
  dsimp only [httpTU_fn_nghttp3_pri_eq, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 8 vc_unfold
  rw [hflU]; dsimp only
  refine ⟨rfl, ⟨blka, hba⟩, ?_⟩
  rw [hua]; dsimp only
  refine ⟨rfl, ⟨blkb, hbb⟩, ?_⟩
  rw [hub]; dsimp only
  vc_unfold
  have hia_int : (BitVec.ofInt IntKind.i32.bits (ia.toNat : Int)).toInt = (ia.toNat : Int) := by
    change (BitVec.ofInt 32 (ia.toNat : Int)).toInt = (ia.toNat : Int)
    rw [BitVec.toInt_ofInt, Int.bmod]; have := ia.isLt; change ia.toNat < 2 ^ 8 at this; omega
  have hib_int : (BitVec.ofInt IntKind.i32.bits (ib.toNat : Int)).toInt = (ib.toNat : Int) := by
    change (BitVec.ofInt 32 (ib.toNat : Int)).toInt = (ib.toNat : Int)
    rw [BitVec.toInt_ofInt, Int.bmod]; have := ib.isLt; change ib.toNat < 2 ^ 8 at this; omega
  by_cases hu : ua = ub
  · subst hu
    simp only [beq_self_eq_true, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    rw [hflI]; dsimp only
    refine ⟨rfl, ⟨blka, hba⟩, ?_⟩
    rw [hia]; dsimp only
    refine ⟨rfl, ⟨blkb, hbb⟩, ?_⟩
    rw [hib]; dsimp only
    vc_unfold
    by_cases hi_eq : ia = ib
    · subst hi_eq
      simp only [hia_int, beq_self_eq_true, decide_true, ↓reduceIte]
      refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
      exact ⟨ba, oa, blka, bb, ob, blkb, ua, ua, ia, ia, rfl, hba, hbb, hua, hub, hia, hib, by simp⟩
    · have hne : ((ia.toNat : Int) == (ib.toNat : Int)) = false :=
        beq_false_of_ne (fun h => hi_eq (BitVec.eq_of_toNat_eq (Int.ofNat.inj h)))
      simp only [hia_int, hib_int, hne, Bool.false_eq_true, decide_false, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      exact ⟨ba, oa, blka, bb, ob, blkb, ua, ua, ia, ib, rfl, hba, hbb, hua, hub, hia, hib, by simp [hi_eq]⟩
  · have hne : ((ua.toNat : Int) == (ub.toNat : Int)) = false :=
      beq_false_of_ne (fun h => hu (BitVec.eq_of_toNat_eq (Int.ofNat.inj h)))
    simp only [hne, Bool.false_eq_true, decide_false, ↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    exact ⟨ba, oa, blka, bb, ob, blkb, ua, ub, ia, ib, rfl, hba, hbb, hua, hub, hia, hib, by simp [hu]⟩

theorem http_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c} (hc : c ∈ Lib.Http.httpTUContracts)
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
          rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨hfName, hpName, hfVal, hpVal, hfWs, hpWs, hfPriEq, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨hstat, hgenv, henum, hszU8, hszI8, hflU, hflI, _, _, _, _⟩, htbls⟩ := http_init_facts hi
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hpPriEq⟩, _, _⟩ := wave6_protos hi
  obtain ⟨_, _, _, ⟨blk9, h9, h9sz, htbl9⟩, ⟨blk10, h10, h10sz, htbl10⟩⟩ := htbls m kept
  change c ∈ [nghttp3_check_header_name_contract, nghttp3_check_header_value_contract,
    nghttp3_pri_eq_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · -- 1. `nghttp3_check_header_name`
    rcases args with _ | ⟨p, _ | ⟨nArg, _ | _⟩⟩ <;> try cases hlen
    have hp_ty := hty _ _ (List.Mem.head _)
    obtain ⟨n, rfl⟩ := hty sizeTy nArg (List.Mem.tail _ (List.Mem.head _))
    have hcall : ∃ s, callState prog env m os "nghttp3_check_header_name" [p, .int .u64 n] = some s := by
      unfold callState; rw [hpName]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hlk9 : (prog.fnStatics "nghttp3_check_header_name" ++ prog.globalEnv).lookup "VALID_HD_NAME_CHARS" = some (9, i8TblTy) := by
      rw [hstat, hgenv]; rfl
    obtain ⟨cfg, hvc⟩ := check_header_name_body prog m os p n (UInt64.ofBitVec n) rfl blk9 hpre hlk9 hszU8 hszI8 h9 h9sz htbl9
    have hwt := WPTerm.callState_of_vcFn (fn := httpTU_fn_nghttp3_check_header_name)
      hfName hpName rfl (erase_annotateCStmt cfg _)
      (fun q hq => by
        change q ∈ [⟨"name", cu8PtrTy⟩, ⟨"len", sizeTy⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨h.1.choose, h.1.choose_spec.1⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun x => (heq x).trans (h.2 x)⟩)
      hvc rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"name", cu8PtrTy⟩, p), (⟨"len", sizeTy⟩, .int .u64 n)] at hpv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl
        · exact valScalarTyped_of_valHasCTy rfl hp_ty
        · exact ⟨n, rfl⟩)
      ⟨rfl, rfl, rfl⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨⟨v, rfl, hpost⟩, hunch⟩ := hwt.post hstar
    refine ⟨fun h => absurd h (by decide), ⟨v, rfl⟩, hpost,
      FramePreserved.of_unchanged (fun b _ => hunch b),
      fun b blk hb0 hne hgk => (hunch b).trans (kept b blk hb0 hne hgk)⟩
  · -- 2. `nghttp3_check_header_value`
    rcases args with _ | ⟨p, _ | ⟨nArg, _ | _⟩⟩ <;> try cases hlen
    have hp_ty := hty _ _ (List.Mem.head _)
    obtain ⟨n, rfl⟩ := hty sizeTy nArg (List.Mem.tail _ (List.Mem.head _))
    have hcall : ∃ s, callState prog env m os "nghttp3_check_header_value" [p, .int .u64 n] = some s := by
      unfold callState; rw [hpVal]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hlkWs : (prog.fnStatics "nghttp3_check_header_value" ++ prog.globalEnv).lookup "is_ws" = none := by
      rw [hstat, hgenv]; rfl
    have hlk10 : (prog.fnStatics "nghttp3_check_header_value" ++ prog.globalEnv).lookup "VALID_HD_VALUE_CHARS" = some (10, i8TblTy) := by
      rw [hstat, hgenv]; rfl
    obtain ⟨cfg, hvc⟩ := check_header_value_body prog m os p n (UInt64.ofBitVec n) rfl blk10 hpre hfWs hpWs hlkWs hlk10 henum hszU8 hszI8 h10 h10sz htbl10
    have hwt := WPTerm.callState_of_vcFn (fn := httpTU_fn_nghttp3_check_header_value)
      hfVal hpVal rfl (erase_annotateCStmt cfg _)
      (fun q hq => by
        change q ∈ [⟨"value", cu8PtrTy⟩, ⟨"len", sizeTy⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨h.1.choose, h.1.choose_spec.1⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun x => (heq x).trans (h.2 x)⟩)
      hvc rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"value", cu8PtrTy⟩, p), (⟨"len", sizeTy⟩, .int .u64 n)] at hpv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl
        · exact valScalarTyped_of_valHasCTy rfl hp_ty
        · exact ⟨n, rfl⟩)
      ⟨rfl, rfl, rfl⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨⟨v, rfl, hpost⟩, hunch⟩ := hwt.post hstar
    refine ⟨fun h => absurd h (by decide), ⟨v, rfl⟩, hpost,
      FramePreserved.of_unchanged (fun b _ => hunch b),
      fun b blk hb0 hne hgk => (hunch b).trans (kept b blk hb0 hne hgk)⟩
  · -- 3. `nghttp3_pri_eq`
    rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨⟨_, hrau⟩, ⟨_, hrai⟩, ⟨_, hrbu⟩, ⟨_, hrbi⟩⟩ := hpre
    obtain ⟨ba, oa, blka, ua, rfl, hba, hua, _⟩ := pri_read_u32_of_nat hflU hrau
    obtain ⟨ba', oa', _, ia, hqa, _, hia, _⟩ := pri_read_u8_of_nat hflI hrai
    injection hqa with h1 h2; subst h1 h2
    obtain ⟨bb, ob, blkb, ub, rfl, hbb, hub, _⟩ := pri_read_u32_of_nat hflU hrbu
    obtain ⟨bb', ob', _, ib, hqb, _, hib, _⟩ := pri_read_u8_of_nat hflI hrbi
    injection hqb with h1 h2; subst h1 h2
    have hcall : ∃ s, callState prog env m os "nghttp3_pri_eq" [.ptr ba oa, .ptr bb ob] = some s := by
      unfold callState; rw [hpPriEq]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := httpTU_fn_nghttp3_pri_eq)
      hfPriEq hpPriEq rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"a", .ptr (.const_ priTy)⟩, ⟨"b", .ptr (.const_ priTy)⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => by
        rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrv, _, _⟩
        exact ⟨_, hrv⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => by
        rcases h with ⟨ba', oa', blka', bb', ob', blkb', ua', ub', ia', ib', ha, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        exact ⟨ba', oa', blka', bb', ob', blkb', ua', ub', ia', ib', ha, h1, h2, h3, h4, h5, h6, h7,
          fun x => (heq x).trans (h8 x), h9⟩)
      (pri_eq_body_early prog hflU hflI) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"a", .ptr (.const_ priTy)⟩, .ptr ba oa), (⟨"b", .ptr (.const_ priTy)⟩, .ptr bb ob)] at hpv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl
        · exact Or.inr ⟨ba, oa, rfl⟩
        · exact Or.inr ⟨bb, ob, rfl⟩)
      ⟨ba, oa, blka, bb, ob, blkb, ua, ub, ia, ib, rfl, hba, hbb, hua, hub, hia, hib⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨ba', oa', _, bb', ob', _, ua', ub', ia', ib', hargs', _, _, hua', hub', hia', hib', rfl, hunch, _⟩ := hwt.post hstar
    injection hargs' with h1 h2; injection h1 with h1a h1b; injection h2 with h2
    injection h2 with h2a h2b; subst h1a h1b h2a h2b
    have hflUS : fieldLayout? prog.tags (.structTy "nghttp3_pri") "urgency" = some (0, u32sTy) := by
      simpa [fieldLayout?, CTy.unqual, priTy] using hflU
    have hflIS : fieldLayout? prog.tags (.structTy "nghttp3_pri") "inc" = some (4, u8sTy) := by
      simpa [fieldLayout?, CTy.unqual, priTy] using hflI
    have hread_eq : ∀ {b' : BlockId} {o' : Int64} {ty : CTy},
        readVal prog.tags m' b' o' ty = readVal prog.tags m b' o' ty := by
      intro b' o' ty; unfold readVal; cases ty.unqual <;> simp only [bind, Option.bind, Mem.readBytes, hunch]
    refine ⟨fun h => absurd h (by decide), ⟨_, rfl⟩, ?_,
      FramePreserved.of_unchanged (fun x _ => hunch x),
      fun x blkx hb0 hne hgk => (hunch x).trans (kept x blkx hb0 hne hgk)⟩
    dsimp only [nghttp3_pri_eq_contract]
    intro v1 hv1 v2 hv2 v3 hv3 v4 hv4
    have h1' : readNatField? prog.tags m' (.ptr ba oa) "nghttp3_pri" "urgency" = some ua'.toNat := by
      simp only [readNatField?, readField?, hflUS, hread_eq, hua', IntKind.signed, bind, Option.bind]; rfl
    have h2' : readNatField? prog.tags m' (.ptr bb ob) "nghttp3_pri" "urgency" = some ub'.toNat := by
      simp only [readNatField?, readField?, hflUS, hread_eq, hub', IntKind.signed, bind, Option.bind]; rfl
    have h3' : readNatField? prog.tags m' (.ptr ba oa) "nghttp3_pri" "inc" = some ia'.toNat := by
      simp only [readNatField?, readField?, hflIS, hread_eq, hia', IntKind.signed, bind, Option.bind]; rfl
    have h4' : readNatField? prog.tags m' (.ptr bb ob) "nghttp3_pri" "inc" = some ib'.toNat := by
      simp only [readNatField?, readField?, hflIS, hread_eq, hib', IntKind.signed, bind, Option.bind]; rfl
    rw [h1'] at hv1; rw [h2'] at hv2; rw [h3'] at hv3; rw [h4'] at hv4
    injection hv1 with hv1; injection hv2 with hv2; injection hv3 with hv3; injection hv4 with hv4
    subst hv1 hv2 hv3 hv4
    by_cases h1 : ua' = ub' <;> by_cases h2 : ia' = ib'
    · subst h1 h2; simp; rfl
    · subst h1
      have hne : ia'.toNat ≠ ib'.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      simp [h2, hne]; rfl
    · have hne : ua'.toNat ≠ ub'.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      simp [h1, hne]; rfl
    · have hne : ua'.toNat ≠ ub'.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      simp [h1, hne]; rfl

/-! ## 5. `nghttp3_pri_eq` -/

theorem pri_eq_body (prog : Prog)
    (hflU : fieldLayout? prog.tags (.const_ priTy) "urgency" = some (0, u32sTy))
    (hflI : fieldLayout? prog.tags (.const_ priTy) "inc" = some (4, u8sTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) httpTU_fn_nghttp3_pri_eq
      (annotateCStmt {} httpTU_fn_nghttp3_pri_eq.body)
      (fun m _ args => ∃ ba oa blka bb ob blkb ua ub ia ib,
        args = [.ptr ba oa, .ptr bb ob] ∧
        m.blocks ba = some blka ∧ m.blocks bb = some blkb ∧
        readVal prog.tags m ba (Int64.ofInt (oa.toInt + (0 : Nat))) u32sTy = some (.int .u32 ua) ∧
        readVal prog.tags m bb (Int64.ofInt (ob.toInt + (0 : Nat))) u32sTy = some (.int .u32 ub) ∧
        readVal prog.tags m ba (Int64.ofInt (oa.toInt + (4 : Nat))) u8sTy = some (.int .u8 ia) ∧
        readVal prog.tags m bb (Int64.ofInt (ob.toInt + (4 : Nat))) u8sTy = some (.int .u8 ib))
      (fun m os args rv m' os' => ∃ ba oa blka bb ob blkb ua ub ia ib,
        args = [.ptr ba oa, .ptr bb ob] ∧
        m.blocks ba = some blka ∧ m.blocks bb = some blkb ∧
        readVal prog.tags m ba (Int64.ofInt (oa.toInt + (0 : Nat))) u32sTy = some (.int .u32 ua) ∧
        readVal prog.tags m bb (Int64.ofInt (ob.toInt + (0 : Nat))) u32sTy = some (.int .u32 ub) ∧
        readVal prog.tags m ba (Int64.ofInt (oa.toInt + (4 : Nat))) u8sTy = some (.int .u8 ia) ∧
        readVal prog.tags m bb (Int64.ofInt (ob.toInt + (4 : Nat))) u8sTy = some (.int .u8 ib) ∧
        rv = .int .i32 (if ua = ub ∧ ia = ib then 1 else 0) ∧ m' = m ∧ os' = os) := by
  rintro m os args _ _ ⟨ba, oa, blka, bb, ob, blkb, ua, ub, ia, ib, rfl, hba, hbb, hua, hub, hia, hib⟩
  dsimp only [httpTU_fn_nghttp3_pri_eq, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 8 vc_unfold
  rw [hflU]; dsimp only
  refine ⟨rfl, ⟨blka, hba⟩, ?_⟩
  rw [hua]; dsimp only
  refine ⟨rfl, ⟨blkb, hbb⟩, ?_⟩
  rw [hub]; dsimp only
  vc_unfold
  have hia_int : (BitVec.ofInt IntKind.i32.bits (ia.toNat : Int)).toInt = (ia.toNat : Int) := by
    change (BitVec.ofInt 32 (ia.toNat : Int)).toInt = (ia.toNat : Int)
    rw [BitVec.toInt_ofInt, Int.bmod]; have := ia.isLt; change ia.toNat < 2 ^ 8 at this; omega
  have hib_int : (BitVec.ofInt IntKind.i32.bits (ib.toNat : Int)).toInt = (ib.toNat : Int) := by
    change (BitVec.ofInt 32 (ib.toNat : Int)).toInt = (ib.toNat : Int)
    rw [BitVec.toInt_ofInt, Int.bmod]; have := ib.isLt; change ib.toNat < 2 ^ 8 at this; omega
  by_cases hu : ua = ub
  · subst hu
    simp only [beq_self_eq_true, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    rw [hflI]; dsimp only
    refine ⟨rfl, ⟨blka, hba⟩, ?_⟩
    rw [hia]; dsimp only
    refine ⟨rfl, ⟨blkb, hbb⟩, ?_⟩
    rw [hib]; dsimp only
    vc_unfold
    by_cases hi_eq : ia = ib
    · subst hi_eq
      simp only [hia_int, beq_self_eq_true, decide_true, ↓reduceIte]
      refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
      exact ⟨ba, oa, blka, bb, ob, blkb, ua, ua, ia, ia, rfl, hba, hbb, hua, hub, hia, hib, by simp⟩
    · have hne : ((ia.toNat : Int) == (ib.toNat : Int)) = false :=
        beq_false_of_ne (fun h => hi_eq (BitVec.eq_of_toNat_eq (Int.ofNat.inj h)))
      simp only [hia_int, hib_int, hne, Bool.false_eq_true, decide_false, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      exact ⟨ba, oa, blka, bb, ob, blkb, ua, ua, ia, ib, rfl, hba, hbb, hua, hub, hia, hib, by simp [hi_eq]⟩
  · have hne : ((ua.toNat : Int) == (ub.toNat : Int)) = false :=
      beq_false_of_ne (fun h => hu (BitVec.eq_of_toNat_eq (Int.ofNat.inj h)))
    simp only [hne, Bool.false_eq_true, decide_false, ↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    exact ⟨ba, oa, blka, bb, ob, blkb, ua, ub, ia, ib, rfl, hba, hbb, hua, hub, hia, hib, by simp [hu]⟩

end Nghttp3.Proof.Http
