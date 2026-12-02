import Libidn2
import Libidn2.Safety
import Libidn2.Proof.Common
import VCGen

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Proof.Unistr

open C99 C99.Sem C99.Spec Machine Libidn2.Spec Libidn2.Proof.Common VCGen VCGen.Call

/-! ## Concrete-memory helpers for byte reads -/

private abbrev u8Ty : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev cu8Ty : CTy := .const_ u8Ty

private theorem int64_ofInt_toInt_eq (x : Int64) : Int64.ofInt x.toInt = x := by
  cases x with
  | ofUInt64 u =>
    cases u with
    | ofBitVec bv =>
      show Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofInt 64 bv.toInt)) = Int64.ofUInt64 (UInt64.ofBitVec bv)
      rw [BitVec.ofInt_toInt]

private theorem int64_toInt_ofInt_nonneg {z : Int} (hlo : 0 ≤ z) (hhi : z < 2 ^ 63) :
    (Int64.ofInt z).toInt = z := by
  show (BitVec.ofInt 64 z).toInt = z
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem allConcreteBytes_get {raw : List MemByte} {bs : List UInt8}
    (h : Libc.allConcreteBytes raw = some bs) {i : Nat} (hi : i < raw.length) :
    ∃ u : UInt8, raw[i] = .byte u := by
  induction raw generalizing bs i with
  | nil => simp at hi
  | cons x xs ih =>
    cases x with
    | byte u =>
      simp only [Libc.allConcreteBytes, bind, Option.bind, pure, Pure.pure] at h
      cases hxs : Libc.allConcreteBytes xs with
      | none => rw [hxs] at h; cases h
      | some bs' =>
        cases i with
        | zero => exact ⟨u, rfl⟩
        | succ j => exact ih hxs (Nat.lt_of_succ_lt_succ hi)
    | _ => simp [Libc.allConcreteBytes] at h

private theorem readBuf_exists_blk {m : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hr : ReadBuf m (.ptr b off) len) :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat + len ≤ blk.size ∧
      ∀ i, i < len → ∃ u : UInt8, blk.bytes (off.toInt.toNat + i) = .byte u := by
  obtain ⟨b', off', raw, bs, hpeq, hrd, hc⟩ := hr
  injection hpeq with h1 h2; subst h1 h2
  obtain ⟨blk, hb, hin, _, hraw_len⟩ := readBytes_spec hrd
  have hin_p : 0 ≤ off.toInt ∧ off.toInt.toNat + len ≤ blk.size := by
    unfold Mem.inBounds at hin; simpa [Bool.and_eq_true] using hin
  refine ⟨blk, hb, hin_p.1, hin_p.2, fun i hi => ?_⟩
  have hraw_eq : raw = (List.range len).map fun j => blk.bytes (off.toInt.toNat + j) := by
    unfold Mem.readBytes at hrd
    rw [hb] at hrd
    simp only [hin, guard, ↓reduceIte, pure, Pure.pure, bind, Option.bind, Option.some.injEq] at hrd
    exact hrd.symm
  have hi_raw : i < raw.length := by rw [hraw_len]; exact hi
  obtain ⟨u, hu⟩ := allConcreteBytes_get hc hi_raw
  have hget : raw[i]'hi_raw = blk.bytes (off.toInt.toNat + i) := by
    simp [hraw_eq]
  rw [← hget]; exact ⟨u, hu⟩

private theorem evalPtrAdd_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {elemTy : CTy} {idx : Int}
    (hsz : sizeofTy tags elemTy = 1)
    (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ (blk.size : Int)) :
    evalPtrAdd strict tags m (.ptr b off) elemTy idx =
      some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  unfold evalPtrAdd
  by_cases h0 : (idx == 0 && strict.allowAddZeroAny) = true
  · simp only [h0, ↓reduceIte]
    have hidx : idx = 0 := by
      have h1 : (idx == 0) = true := (Bool.and_eq_true _ _ |>.mp h0).1
      exact beq_iff_eq.mp h1
    subst hidx
    simp only [Int.add_zero, int64_ofInt_toInt_eq]
  · have hf : (idx == 0 && strict.allowAddZeroAny) = false := Bool.eq_false_iff.mpr h0
    have hm1 : (max 1 (1 : Nat) : Int) = 1 := rfl
    simp only [hf, Bool.false_eq_true, ↓reduceIte, hb, hsz, hm1, Int.mul_one, hlo, hhi, decide_true,
      Bool.and_self, guard, pure, Pure.pure, bind, Option.bind]

private theorem evalPtrAdd_u8_i32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {elemTy : CTy} {idx : Int}
    (hsz : sizeofTy tags elemTy = 1) (hb : m.blocks b = some blk)
    (hidx_lo : -(2 ^ 31) ≤ idx) (hidx_hi : idx < 2 ^ 31)
    (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ (blk.size : Int)) :
    evalPtrAdd strict tags m (.ptr b off) elemTy (BitVec.ofInt IntKind.i32.bits idx).toInt =
      some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  have hi : (BitVec.ofInt IntKind.i32.bits idx).toInt = idx := by
    rw [BitVec.toInt_ofInt]; change idx.bmod (2 ^ 32) = idx
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hi]; exact evalPtrAdd_byte hsz hb hlo hhi

private theorem readVal_u8_at {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {len : Nat} {ty : CTy} (hty : ty.unqual = .int .u8)
    (hr : ReadBuf m (.ptr b off) len) {i : Nat} (hi : i < len) :
    ∃ v : BitVec IntKind.u8.bits,
      Sem.readVal tags m b (Int64.ofInt (off.toInt + (i : Int))) ty = some (.int .u8 v) := by
  obtain ⟨blk, hb, hlo, hhi, hbytes⟩ := readBuf_exists_blk hr
  obtain ⟨u, hu⟩ := hbytes i hi
  have hpd : ptrDiffLimit = 2 ^ 63 := rfl
  have hszlt : blk.size < 2 ^ 63 := by rw [← hpd]; exact blk.sizeLt
  have hoff_i : (Int64.ofInt (off.toInt + (i : Int))).toInt = off.toInt + (i : Int) :=
    int64_toInt_ofInt_nonneg (by omega) (by omega)
  have htoNat' : (off.toInt + (i : Int)).toNat = off.toInt.toNat + i := by omega
  have htoNat : (Int64.ofInt (off.toInt + (i : Int))).toInt.toNat = off.toInt.toNat + i := by
    rw [hoff_i, htoNat']
  have hin : Mem.inBounds blk (Int64.ofInt (off.toInt + (i : Int))) 1 = true := by
    unfold Mem.inBounds; rw [hoff_i, htoNat']
    have h1 : 0 ≤ off.toInt + (i : Int) := by omega
    have h2 : off.toInt.toNat + i + 1 ≤ blk.size := by omega
    simp only [h1, h2, decide_true, Bool.and_self]
  have hal : Mem.isAligned blk (Int64.ofInt (off.toInt + (i : Int))) 1 = true := by
    unfold Mem.isAligned; rw [hoff_i]
    have h1 : 0 ≤ off.toInt + (i : Int) := by omega
    simp [h1, Nat.mod_one]
  have hrd1 : m.readBytes b (Int64.ofInt (off.toInt + (i : Int))) 1 = some [.byte u] := by
    unfold Mem.readBytes; rw [hb]
    simp only [hin, guard, ↓reduceIte, pure, Pure.pure, bind, Option.bind,
      List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      Nat.add_zero, htoNat, hu]
  have hdec : Mem.decodeInt .u8 [.byte u] = some (BitVec.ofNat IntKind.u8.bits u.toNat) := by
    unfold Mem.decodeInt; simp [Mem.decodeInt.go, IntKind.bytes, IntKind.bits]
  refine ⟨BitVec.ofNat IntKind.u8.bits u.toNat, ?_⟩
  have hal' : Mem.isAligned blk (Int64.ofInt (off.toInt + (i : Int))) IntKind.u8.align = true := hal
  have hrd1' : m.readBytes b (Int64.ofInt (off.toInt + (i : Int))) IntKind.u8.bytes = some [.byte u] := hrd1
  unfold Sem.readVal
  rw [hty]
  simp only [CTy.unqual, CTy.intKind?, hb, hal', hrd1', hdec, guard, ↓reduceIte,
    pure, Pure.pure, bind, Option.bind]

private theorem readVal_u8_zero {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {len : Nat} {ty : CTy} (hty : ty.unqual = .int .u8)
    (hr : ReadBuf m (.ptr b off) len) (hlen : 0 < len) :
    ∃ v : BitVec IntKind.u8.bits, Sem.readVal tags m b off ty = some (.int .u8 v) := by
  obtain ⟨v, hv⟩ := readVal_u8_at (tags := tags) hty hr hlen
  simp only [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_eq] at hv
  exact ⟨v, hv⟩

private theorem readVal_u8_at_int {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {len : Nat} {ty : CTy} (hty : ty.unqual = .int .u8)
    (hr : ReadBuf m (.ptr b off) len) (idx : Int) (hlo : 0 ≤ idx) (hhi : idx < (len : Int)) :
    ∃ v : BitVec IntKind.u8.bits,
      Sem.readVal tags m b (Int64.ofInt (off.toInt + idx)) ty = some (.int .u8 v) := by
  obtain ⟨v, hv⟩ := readVal_u8_at (tags := tags) hty hr (i := idx.toNat) (by omega)
  have heq : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hlo
  rw [heq] at hv; exact ⟨v, hv⟩

/-! ## `u8_mblen` (`gl/unistr/u8-mblen.c`) -/

private theorem u64_i32_2 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 2).toInt).toNat = 2 := rfl
private theorem u64_i32_3 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 3).toInt).toNat = 3 := rfl
private theorem u64_i32_4 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat = 4 := rfl

local macro "vcu" : tactic => `(tactic| (vc_unfold; vc_unfold; vc_unfold))

local macro "ret_ok" : tactic =>
  `(tactic| (vcu; first
    | exact ⟨fun _ => rfl, _, rfl, by decide, by decide⟩
    | exact ⟨⟨by decide, by decide⟩, fun _ => rfl, _, rfl, by decide, by decide⟩
    | exact ⟨_, rfl, by decide, by decide⟩
    | exact ⟨⟨by decide, by decide⟩, _, rfl, by decide, by decide⟩))

local macro "dead_branch" : tactic =>
  `(tactic| (intro hdead; first
    | exact absurd rfl hdead
    | exact absurd (by decide) hdead))

local macro "step_reads" "[" hs:Lean.Parser.Tactic.rwRule,* "]" : tactic =>
  `(tactic| (
    try dsimp only [cu8Ty, u8Ty] at *
    vcu
    repeat first
      | dead_branch
      | ret_ok
      | (exact ⟨_, rfl⟩)
      | (first $[| rw [$hs]]*; vcu)
      | (simp only [vcReadHeapPlace, isNonAggRvalTy, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, true_and, exists_eq, exists_eq']; vcu)
      | (refine ⟨?_, ?_⟩ <;> vcu)
      | (intro _; vcu)))

private theorem u8_mblen_body (prog : Prog)
    (hsz_u8 : sizeofTy prog.tags u8Ty = 1)
    (hsz_cu8 : sizeofTy prog.tags cu8Ty = 1)
    (s : Val) (n : BitVec IntKind.u64.bits) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) GlUnistr.U8Mblen.sourceTU_fn_u8_mblen
      (annotateCStmt {} GlUnistr.U8Mblen.sourceTU_fn_u8_mblen.body)
      (fun m _ args => args = [s, .int .u64 n] ∧ (n = 0 ∨ ReadBuf m s (min n.toNat 4)))
      (fun m _ _ rv m' _ => (∀ k, m'.blocks k = m.blocks k) ∧
        ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ -1 ≤ r.toInt ∧ r.toInt ≤ 4) := by
  intro m os args _ _ ha
  obtain ⟨rfl, hpre⟩ := ha
  dsimp only [GlUnistr.U8Mblen.sourceTU_fn_u8_mblen, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero,
    List.length_cons, List.length_nil, List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  vc_unfold; vc_unfold; vc_unfold
  refine ⟨?_, ?_⟩
  · intro hgt
    have hn_pos : 0 < n.toNat := by simp at hgt; omega
    have hrb : ReadBuf m s (min n.toNat 4) := by
      rcases hpre with rfl | hrb
      · simp at hn_pos
      · exact hrb
    obtain ⟨bs, os_, raw, us, rfl, hrd, hc⟩ := hrb
    have hrb' : ReadBuf m (.ptr bs os_) (min n.toNat 4) := ⟨bs, os_, raw, us, rfl, hrd, hc⟩
    obtain ⟨blk, hb, hlo, hhi, _⟩ := readBuf_exists_blk hrb'
    obtain ⟨c0, hrc0⟩ := readVal_u8_zero (tags := prog.tags) (ty := cu8Ty) rfl hrb' (by omega)
    vc_unfold
    refine ⟨⟨blk, hb⟩, ?_⟩
    rw [hrc0]
    vc_unfold
    rw [hsz_u8]
    refine ⟨by decide, by omega, ⟨c0, rfl⟩, fun _ _ => ?_⟩
    vcu
    refine ⟨?_, ?_⟩
    · intro _; vcu; refine ⟨?_, ?_⟩ <;> (intro _; ret_ok)
    · intro _
      vcu
      refine ⟨?_, ?_⟩
      · intro _
        vcu
        refine ⟨?_, ?_⟩
        · intro _
          vcu
          refine ⟨?_, ?_⟩
          · intro hge2
            rw [u64_i32_2] at hge2; have hn2 : 2 ≤ n.toNat := by simp at hge2; omega
            have hadd1 := evalPtrAdd_u8_i32 (tags := prog.tags) (off := os_) (elemTy := cu8Ty) (idx := 1) hsz_cu8 hb (by omega) (by omega) (by omega) (by omega)
            obtain ⟨c1, hrc1⟩ := readVal_u8_at_int (tags := prog.tags) (ty := cu8Ty) rfl hrb' 1 (by omega) (by omega)
            step_reads [hadd1, hb, hrc1]
          · intro _; step_reads []
        · intro _
          vcu
          refine ⟨?_, ?_⟩
          · intro _
            vcu
            refine ⟨?_, ?_⟩
            · intro hge3
              rw [u64_i32_3] at hge3; have hn3 : 3 ≤ n.toNat := by simp at hge3; omega
              have hadd1 := evalPtrAdd_u8_i32 (tags := prog.tags) (off := os_) (elemTy := cu8Ty) (idx := 1) hsz_cu8 hb (by omega) (by omega) (by omega) (by omega)
              have hadd2 := evalPtrAdd_u8_i32 (tags := prog.tags) (off := os_) (elemTy := cu8Ty) (idx := 2) hsz_cu8 hb (by omega) (by omega) (by omega) (by omega)
              obtain ⟨c1, hrc1⟩ := readVal_u8_at_int (tags := prog.tags) (ty := cu8Ty) rfl hrb' 1 (by omega) (by omega)
              obtain ⟨c2, hrc2⟩ := readVal_u8_at_int (tags := prog.tags) (ty := cu8Ty) rfl hrb' 2 (by omega) (by omega)
              step_reads [hadd1, hadd2, hb, hrc1, hrc2]
            · intro _; step_reads []
          · intro _
            vcu
            refine ⟨?_, ?_⟩
            · intro _
              vcu
              refine ⟨?_, ?_⟩
              · intro hge4
                rw [u64_i32_4] at hge4; have hn4 : 4 ≤ n.toNat := by simp at hge4; omega
                have hadd1 := evalPtrAdd_u8_i32 (tags := prog.tags) (off := os_) (elemTy := cu8Ty) (idx := 1) hsz_cu8 hb (by omega) (by omega) (by omega) (by omega)
                have hadd2 := evalPtrAdd_u8_i32 (tags := prog.tags) (off := os_) (elemTy := cu8Ty) (idx := 2) hsz_cu8 hb (by omega) (by omega) (by omega) (by omega)
                have hadd3 := evalPtrAdd_u8_i32 (tags := prog.tags) (off := os_) (elemTy := cu8Ty) (idx := 3) hsz_cu8 hb (by omega) (by omega) (by omega) (by omega)
                obtain ⟨c1, hrc1⟩ := readVal_u8_at_int (tags := prog.tags) (ty := cu8Ty) rfl hrb' 1 (by omega) (by omega)
                obtain ⟨c2, hrc2⟩ := readVal_u8_at_int (tags := prog.tags) (ty := cu8Ty) rfl hrb' 2 (by omega) (by omega)
                obtain ⟨c3, hrc3⟩ := readVal_u8_at_int (tags := prog.tags) (ty := cu8Ty) rfl hrb' 3 (by omega) (by omega)
                step_reads [hadd1, hadd2, hadd3, hb, hrc1, hrc2, hrc3]
              · intro _; step_reads []
            · intro _; ret_ok
      · intro _; ret_ok
  · intro _; ret_ok

theorem u8_mblen_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ GlUnistr.U8Mblen.sourceTUContracts)
    (m : Mem) (os : OSState) (args : List Val)
    (len : args.length = c.paramTys.length)
    (typed : ∀ p ∈ c.paramTys.zip args, ValHasCTy p.1 p.2)
    (pre : c.pre prog.tags (fun _ => False) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b) := by
  have link := initProg_progOfTUs init
  change c ∈ [GlUnistr.U8Mblen.u8_mblen_contract] at hc
  rw [List.mem_singleton] at hc; subst hc
  change args.length = 2 at len
  obtain ⟨sp, nv, rfl⟩ : ∃ v1 v2, args = [v1, v2] := by
    cases args with | nil => simp at len | cons a tl => cases tl with | nil => simp at len | cons b tl2 => cases tl2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at len
  have hts : ValHasCTy (.ptr cu8Ty) sp := typed _ (List.Mem.head _)
  obtain ⟨n, rfl⟩ : ∃ bv : BitVec 64, nv = .int .u64 bv := typed _ (List.Mem.tail _ (List.Mem.head _))
  have fn : prog.fns "u8_mblen" = some GlUnistr.U8Mblen.sourceTU_fn_u8_mblen := by rw [link.2.1]; cbv
  have sig : prog.fnProtos "u8_mblen" = some (GlUnistr.U8Mblen.sourceTU_fn_u8_mblen.retTy,
      GlUnistr.U8Mblen.sourceTU_fn_u8_mblen.params.map (·.ty), false) := by rw [link.2.2.1]; cbv
  have call : ∃ s, callState prog env m os "u8_mblen" [sp, .int .u64 n] = some s := by
    unfold callState; rw [sig]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := call
  have hpre' : n = 0 ∨ ReadBuf m sp (min n.toNat 4) := by
    rcases pre with h0 | hrb
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr hrb
  have wp := WPTerm.callState_of_vcFn (fn := GlUnistr.U8Mblen.sourceTU_fn_u8_mblen)
    fn sig rfl (erase_annotateCStmt {} _)
    (fun q h => by
      change q ∈ GlUnistr.U8Mblen.sourceTU_fn_u8_mblen.params at h
      simp only [GlUnistr.U8Mblen.sourceTU_fn_u8_mblen, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => let ⟨r, hr, _⟩ := h.2; ⟨r, hr⟩⟩)
    (fun _ _ _ _ _ _ _ _ same h => ⟨fun k => (same k).trans (h.1 k), h.2⟩)
    (u8_mblen_body prog (by rw [link.1]; cbv) (by rw [link.1]; cbv) sp n)
    rfl (fun pv h => by
      change pv ∈ GlUnistr.U8Mblen.sourceTU_fn_u8_mblen.params.zip [sp, .int .u64 n] at h
      simp only [GlUnistr.U8Mblen.sourceTU_fn_u8_mblen, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hts
      · exact ⟨n, rfl⟩)
    ⟨rfl, hpre'⟩ hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨hmem, r, rfl, hlo, hhi⟩ := wp.post hr
  exact ⟨⟨r, rfl⟩, ⟨hlo, hhi⟩, FramePreserved.of_unchanged fun k _ => hmem k⟩

end Libidn2.Proof.Unistr
