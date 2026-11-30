import Zlib.Proof.Gzread.Look.VC.VC18
import Zlib.Proof.Deflate.Api.GetDict

/-! # `gz_look`, magic header: the byte atoms `strm->next_in[i] op n` (`Zlib.Proof.GzreadLookVC24`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzLookNextInEl : CTy := (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).const_

theorem vcBinary_u8_lit_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .eq ∨ op = .lt) (b : BitVec 8) {n : Int} (hn0 : 0 ≤ n) (hn : n < 2 ^ 31) {t1 : CTy}
    (ht1 : t1.intKind? = some .u8) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op (b.toNat : Int) n then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .u8 b) t1 (Sem.ofIntCast .i32 n) (.int .i32) K := by
  have hua : IntKind.u8.usualArith IntKind.i32 = .i32 := rfl
  have hb : (BitVec.ofInt 32 (b.toNat : Int)).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_ofInt]; have := b.isLt; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hnn : (BitVec.ofInt 32 (BitVec.ofInt 32 n).toInt).toInt = n := by
    rw [BitVec.ofInt_toInt, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
    rw [hua]
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
    rw [hb, hnn]
    exact ⟨trivial, hk⟩

theorem sizeofTy_nextInEl (tags : TypeEnv) : sizeofTy tags gzLookNextInEl = 1 := by
  rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl

theorem gzLook_byteAtom {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {gz : BlockId} {mm : Mem} {osm : OSState} {op : BinOp} (hop : op = .eq ∨ op = .lt)
    {i n : Int} {ib : BlockId} {io : Int64} {blk : Block} {b : BitVec 8}
    (hni : readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "next_in" = some (.ptr ib io))
    (hib : mm.blocks ib = some blk) (h0 : 0 ≤ io.toInt + i) (h1 : io.toInt + i ≤ blk.size)
    (hi0 : 0 ≤ i) (hi1 : i < 2 ^ 31) (hn0 : 0 ≤ n) (hn : n < 2 ^ 31)
    (hrd : Sem.readVal prog.tags mm ib (Int64.ofInt (io.toInt + i)) gzLookNextInEl = some (.int .u8 b)) :
    vcExprR prog zlibPointerConfig contracts gEnv
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } [] [] (gzLookByteAtom op i n)
      (gzPure { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } (Sem.cmpOrd op (b.toNat : Int) n)) := by
  have hii : (BitVec.ofInt 32 i).toInt = i := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  dsimp only [gzLookByteAtom]
  rw [vcExprR_binary_mk, vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "next_in") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .ptr ib io)
    (zStreamLayoutOK_of_init h) rfl (hrf := hni) (hk := ?_)
  rw [vcExprR_lit_mk]
  simp only [Sem.ofIntCast, valAsInt?_int, CTy.decay, CTy.unqual, IntKind.signed, ↓reduceIte]
  have hii' : (BitVec.ofInt IntKind.i32.bits i).toInt = i := hii
  rw [hii', DeflateApi.evalPtrAdd_u8 (sizeofTy_nextInEl _) hib h0 h1]
  dsimp only [vcReadHeapPlace, CTy.unqual]
  refine ⟨by decide, ⟨blk, hib⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  rw [hrd]
  dsimp only
  rw [vcExprR_lit_mk]
  exact vcBinary_u8_lit_cmp hop b hn0 hn rfl ⟨rfl, rfl⟩

/-- The magic-header `if` with the byte atoms discharged from the four bytes at `next_in`. -/
theorem gzLook_magicF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {kNorm kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop}
    {kg : String → SymState → Prop} {gz : BlockId} {mm : Mem} {osm : OSState}
    {a : Nat} {ib : BlockId} {io : Int64} {blk : Block} {bs : Fin 4 → BitVec 8}
    (hav : readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (hni : readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "next_in" = some (.ptr ib io))
    (hib : mm.blocks ib = some blk)
    (hbytes : 3 < a → 0 ≤ io.toInt ∧ io.toInt + 4 ≤ blk.size ∧
      ∀ j : Fin 4, Sem.readVal prog.tags mm ib (Int64.ofInt (io.toInt + (j : Nat))) gzLookNextInEl =
        some (.int .u8 (bs j)))
    (HT : (decide (3 < a) && Sem.cmpOrd .eq ((bs 0).toNat : Int) 31 && Sem.cmpOrd .eq ((bs 1).toNat : Int) 139 &&
        Sem.cmpOrd .eq ((bs 2).toNat : Int) 8) = true → Sem.cmpOrd .lt ((bs 3).toNat : Int) 32 = true →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } gzLookMagicBlock)
    (HE : ((decide (3 < a) && Sem.cmpOrd .eq ((bs 0).toNat : Int) 31 && Sem.cmpOrd .eq ((bs 1).toNat : Int) 139 &&
        Sem.cmpOrd .eq ((bs 2).toNat : Int) 8) = false ∨ Sem.cmpOrd .lt ((bs 3).toNat : Int) 32 = false) →
      kNorm { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg }
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } gzLookMagicStmt := by
  have hA : ∀ {P : Bool}, (decide (3 < a) && P) = true → 3 < a := fun hp => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
  have hA2 : ∀ {P Q : Bool}, (decide (3 < a) && P && Q) = true → 3 < a := fun hp => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1
  have hA3 : ∀ {P Q R : Bool}, (decide (3 < a) && P && Q && R) = true → 3 < a := fun hp => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
  refine gzLook_magic h hav ha (fun hp => ?_) (fun hp => ?_) (fun hp => ?_) (fun hp => ?_) HT HE
  · obtain ⟨h0, h4, hr⟩ := hbytes (of_decide_eq_true hp)
    exact gzLook_byteAtom h (Or.inl rfl) hni hib (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hr 0)
  · obtain ⟨h0, h4, hr⟩ := hbytes (hA hp)
    exact gzLook_byteAtom h (Or.inl rfl) hni hib (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hr 1)
  · obtain ⟨h0, h4, hr⟩ := hbytes (hA2 hp)
    exact gzLook_byteAtom h (Or.inl rfl) hni hib (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hr 2)
  · obtain ⟨h0, h4, hr⟩ := hbytes (hA3 hp)
    exact gzLook_byteAtom h (Or.inr rfl) hni hib (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hr 3)

end Zlib.Proof
