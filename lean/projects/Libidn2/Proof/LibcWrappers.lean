import C99.Proof.InitNames
import VCGen.Call
import VCGen.AutoCore
import VCGen.LibcSpecs
import Libidn2.Proof.Common

set_option maxRecDepth 2000000

/-!
# Verified Proofs for Libc-Wrapping Exports in `Libidn2`

Proves all 4 public exports that delegate directly to modeled libc primitives:
- `idn2_free` (`lib/free.c`, via `VCGen.freeSpec`)
- `u8_strlen` (`gl/unistr/u8-strlen.c`, via `VCGen.strlenSpec`)
- `u32_cpy` (`gl/unistr/u32-cpy.c`, via `VCGen.memcpySpec`)
- `memeq` (`gl/string.c`, via `SepLogic.PCM` + `frameHalfPCM` + `Libc.ExtOk.memcmp_ok`)
-/

namespace Libidn2.Proof.LibcWrappers

open Machine C99 C99.Sem C99.Spec C99.Proof
open Libidn2.Spec Libidn2.Free Libidn2.Proof.Common

section VCGenProofs

open VCGen VCGen.Call

/-! ## 1. `idn2_free` (`lib/free.c`) -/

private def freeSpecs (prog : Prog) (hf : prog.fns "free" = none) :
    SpecEnv prog strict Libc.ExtStep
  | "free" => some (VCGen.freeSpec hf fun _ _ _ _ => Iff.rfl)
  | _ => none

private theorem free_body (prog : Prog) (hf : prog.fns "free" = none) (ptr : Val)
    (hp : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (noEnum : enumConst? prog.tags "free" = none)
    (symbol : (prog.fnStatics "idn2_free" ++ prog.globalEnv).lookup "free" = none) :
    vcFn prog strict (freeSpecs prog hf) freeTU_fn_idn2_free
      (annotateCStmt {} freeTU_fn_idn2_free.body)
      (fun m _ args => args = [ptr] ∧ Freeable m ptr)
      (fun m _ _ rv m' _ => rv = .void ∧ Released m m' ptr) := by
  intro m os args ht _ ha
  obtain ⟨rfl, ready⟩ := ha
  have ptrTyped := ht _ (List.Mem.head (as := []))
  change ptr = .null ∨ ∃ b off, ptr = .ptr b off at ptrTyped
  have castArgs : coerceCallArgs m [.ptr .void] false [(ptr, .ptr .void)] = some [ptr] := by
    rcases ptrTyped with rfl | ⟨b, off, rfl⟩ <;> rfl
  have definedPtr : ptr ≠ .undef := by
    rcases ptrTyped with rfl | ⟨b, off, rfl⟩ <;> intro h <;> cases h
  dsimp only [freeTU_fn_idn2_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons,
    List.length_nil]
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [symbol, noEnum, hp, Option.map_some, freeSpecs, VCGen.freeSpec, CallSpec.of_ext]
  vc_unfold
  vc_unfold
  refine ⟨definedPtr, ?_⟩
  rw [castArgs]
  constructor
  · rcases ready with rfl | ⟨b, blk, rfl, live, kind⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl, blk, live, kind⟩
  · intro rv m' os' post
    exact ⟨fun h => post.2.2.2.1 (by rw [h]), fun b h => post.2.2.2.2 b (by rw [h])⟩

private theorem free_frame {m m' : Mem} {ptr : Val} (ready : Freeable m ptr)
    (h : Released m m' ptr) :
    FramePreserved m m' (writes [ptr]) := by
  rcases ready with rfl | ⟨b, blk, rfl, live, _⟩
  · exact FramePreserved.of_unchanged fun k _ => h.1 rfl k
  · have result := h.2 b rfl
    constructor
    · intro k _ outside
      apply result.2
      rintro rfl
      exact outside ⟨_, List.Mem.head _, rfl⟩
    · intro k data absent present _
      have ne : k ≠ b := by rintro rfl; rw [live] at absent; contradiction
      rw [result.2 k ne, absent] at present
      contradiction

theorem free_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ Libidn2.Free.freeTUContracts)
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
  change c ∈ [idn2_free_contract] at hc
  rw [List.mem_singleton] at hc; subst hc
  have hf : prog.fns "free" = none := by rw [link.2.1]; cbv
  have symbol : (prog.fnStatics "idn2_free" ++ prog.globalEnv).lookup "free" = none :=
    initProg_lookup_none _ _ init (by decide) (by decide) (by cbv)
  have h1 : args.length = 1 := len
  obtain ⟨ptr, rfl⟩ : ∃ v, args = [v] := by
    cases args with
    | nil => simp at h1
    | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at h1
  have hp := typed (.ptr .void, ptr) (List.Mem.head _)
  have ready : Freeable m ptr := pre
  have fn : prog.fns "idn2_free" = some freeTU_fn_idn2_free := by rw [link.2.1]; cbv
  have sig : prog.fnProtos "idn2_free" = some (freeTU_fn_idn2_free.retTy,
      freeTU_fn_idn2_free.params.map (·.ty), false) := by rw [link.2.2.1]; cbv
  have call : ∃ s, callState prog env m os "idn2_free" [ptr] = some s := by
    unfold callState; rw [sig]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := call
  have wp := WPTerm.callState_of_vcFn (fn := freeTU_fn_idn2_free)
    fn sig rfl (erase_annotateCStmt {} _)
    (fun p h => by change p ∈ [⟨"ptr", .ptr .void⟩] at h; rw [List.mem_singleton] at h; subst p; rfl)
    (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
    (fun _ _ _ _ _ _ _ _ same h => ⟨h.1, fun hn k => (same k).trans (h.2.1 hn k),
      fun b hptr => ⟨(same b).trans (h.2.2 b hptr).1, fun k ne => (same k).trans ((h.2.2 b hptr).2 k ne)⟩⟩)
    (free_body prog hf ptr (by rw [link.2.2.1]; cbv) (by rw [link.1]; cbv) symbol)
    rfl (fun pv h => by change pv ∈ [(⟨"ptr", .ptr .void⟩, ptr)] at h; rw [List.mem_singleton] at h; subst pv; exact hp)
    ⟨rfl, ready⟩ hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨rfl, h⟩ := wp.post hr
  exact ⟨rfl, h, free_frame ready h⟩

/-! ## 2. `u8_strlen` (`gl/unistr/u8-strlen.c`) -/

private def strlenSpecs (prog : Prog) (hs : prog.fns "strlen" = none) :
    SpecEnv prog strict Libc.ExtStep
  | "strlen" => some (VCGen.strlenSpec hs fun _ _ _ _ => Iff.rfl)
  | _ => none

private theorem u8_strlen_body (prog : Prog) (hs : prog.fns "strlen" = none)
    (b : BlockId) (off : Int64) (len0 : Nat)
    (hp : prog.fnProtos "strlen" = some (.int .u64, [.ptr (.const_ (.int .i8))], false))
    (noEnum : enumConst? prog.tags "strlen" = none)
    (symbol : (prog.fnStatics "u8_strlen" ++ prog.globalEnv).lookup "strlen" = none) :
    vcFn prog strict (strlenSpecs prog hs) GlUnistr.U8Strlen.sourceTU_fn_u8_strlen
      (annotateCStmt {} GlUnistr.U8Strlen.sourceTU_fn_u8_strlen.body)
      (fun m _ args => args = [.ptr b off] ∧ m.strlenAt b off = some len0)
      (fun m _ _ rv m' _ => (∀ k, m'.blocks k = m.blocks k) ∧ rv = .int .u64 (BitVec.ofNat 64 len0)) := by
  intro m os args _ _ ha
  obtain ⟨rfl, hlen⟩ := ha
  dsimp only [GlUnistr.U8Strlen.sourceTU_fn_u8_strlen, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero,
    List.length_cons, List.length_nil]
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [symbol, noEnum, hp, Option.map_some, strlenSpecs, VCGen.strlenSpec, CallSpec.of_ext]
  vc_unfold
  vc_unfold
  refine ⟨⟨b, off, len0, rfl, hlen⟩, ?_⟩
  intro rv m' os' post
  obtain ⟨hmem, _, b', off', hargs, _, hfn_len⟩ := post
  injection hargs with hptr; injection hptr with h1 h2; subst h1 h2
  have hrv := hfn_len len0 hlen
  subst hrv
  exact ⟨hmem.2, by
    unfold ofIntCast valIntNum; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
    have hlt := (BitVec.ofNat 64 len0).isLt
    omega⟩

theorem u8_strlen_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ GlUnistr.U8Strlen.sourceTUContracts)
    (m : Mem) (os : OSState) (args : List Val)
    (len : args.length = c.paramTys.length)
    (pre : c.pre prog.tags (fun _ => False) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b) := by
  have link := initProg_progOfTUs init
  change c ∈ [GlUnistr.U8Strlen.u8_strlen_contract] at hc
  rw [List.mem_singleton] at hc; subst hc
  change args.length = 1 at len
  obtain ⟨p, rfl⟩ : ∃ v, args = [v] := by
    cases args with | nil => simp at len | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at len
  obtain ⟨b, off, len0, rfl, hlen⟩ := pre
  have hs_none : prog.fns "strlen" = none := by rw [link.2.1]; cbv
  have symbol : (prog.fnStatics "u8_strlen" ++ prog.globalEnv).lookup "strlen" = none :=
    initProg_lookup_none _ _ init (by decide) (by decide) (by cbv)
  have fn : prog.fns "u8_strlen" = some GlUnistr.U8Strlen.sourceTU_fn_u8_strlen := by rw [link.2.1]; cbv
  have sig : prog.fnProtos "u8_strlen" = some (GlUnistr.U8Strlen.sourceTU_fn_u8_strlen.retTy,
      GlUnistr.U8Strlen.sourceTU_fn_u8_strlen.params.map (·.ty), false) := by rw [link.2.2.1]; cbv
  have call : ∃ s, callState prog env m os "u8_strlen" [.ptr b off] = some s := by
    unfold callState; rw [sig]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := call
  have wp := WPTerm.callState_of_vcFn (fn := GlUnistr.U8Strlen.sourceTU_fn_u8_strlen)
    fn sig rfl (erase_annotateCStmt {} _)
    (fun q h => by
      change q ∈ [⟨"s", .ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))⟩] at h
      rw [List.mem_singleton] at h; subst q; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨BitVec.ofNat 64 len0, h.2⟩⟩)
    (fun _ _ _ _ _ _ _ _ same h => ⟨fun k => (same k).trans (h.1 k), h.2⟩)
    (u8_strlen_body prog hs_none b off len0 (by rw [link.2.2.1]; cbv) (by rw [link.1]; cbv) symbol)
    rfl (fun pv h => by
      change pv ∈ [(⟨"s", .ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))⟩, .ptr b off)] at h
      rw [List.mem_singleton] at h; subst pv; exact Or.inr ⟨b, off, rfl⟩)
    ⟨rfl, hlen⟩ hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨hmem, rfl⟩ := wp.post hr
  obtain ⟨blk, _, _, hlt, _⟩ := strlenAt_spec hlen
  have hpd : ptrDiffLimit = 2 ^ 63 := rfl
  have hszlt : blk.size < 2 ^ 63 := by rw [← hpd]; exact blk.sizeLt
  have htoNat : (BitVec.ofNat 64 len0).toNat = len0 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨BitVec.ofNat 64 len0, rfl⟩, ?_, FramePreserved.of_unchanged fun k _ => hmem k⟩
  exact ⟨b, off, rfl, by simpa [UInt64.toNat, htoNat] using hlen⟩

/-! ## 3. `u32_cpy` (`gl/unistr/u32-cpy.c`) -/

private def memcpySpecs (prog : Prog) (hm : prog.fns "memcpy" = none) :
    SpecEnv prog strict Libc.ExtStep
  | "memcpy" => some (VCGen.memcpySpec hm fun _ _ _ _ => Iff.rfl)
  | _ => none

private theorem blockWrittenAt_readBytes {m' : Mem} {bd : BlockId} {od : Int64}
    {blk blk' : Block} {raw : List MemByte}
    (hb' : m'.blocks bd = some blk')
    (hwa : BlockWrittenAt blk blk' od raw)
    (hlo : 0 ≤ od.toInt) (hhi : od.toInt + raw.length ≤ blk.size) :
    m'.readBytes bd od raw.length = some raw := by
  unfold Mem.readBytes
  rw [hb']
  have hsz : blk'.size = blk.size := hwa.1.1
  have hin : Mem.inBounds blk' od raw.length = true := by
    unfold Mem.inBounds
    have h1 : od.toInt.toNat + raw.length ≤ blk'.size := by omega
    simp only [hlo, h1, decide_true, Bool.and_self]
  simp only [hin, guard_true, pure, Pure.pure, bind, Option.bind, Option.some.injEq]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range]
  rw [hwa.2 (od.toInt.toNat + i)]
  have hc : od.toInt.toNat ≤ od.toInt.toNat + i ∧ od.toInt.toNat + i < od.toInt.toNat + raw.length :=
    ⟨by omega, by omega⟩
  have hsub : od.toInt.toNat + i - od.toInt.toNat = i := by omega
  simp only [hc, and_self, ↓reduceIte, hsub, List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem u32_cpy_body (prog : Prog) (hm : prog.fns "memcpy" = none)
    (dest src : Val) (n : BitVec 64)
    (hp : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false))
    (noEnum : enumConst? prog.tags "memcpy" = none)
    (symbol : (prog.fnStatics "u32_cpy" ++ prog.globalEnv).lookup "memcpy" = none)
    (hsz_u32 : sizeofTy prog.tags (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) = 4) :
    vcFn prog strict (memcpySpecs prog hm) GlUnistr.U32Cpy.sourceTU_fn_u32_cpy
      (annotateCStmt {} GlUnistr.U32Cpy.sourceTU_fn_u32_cpy.body)
      (fun m _ args => args = [dest, src, .int .u64 n] ∧ CopyU32Pre m dest src (UInt64.ofBitVec n))
      (fun m _ _ rv m' _ =>
        CopyU32Post m m' dest src (UInt64.ofBitVec n) rv ∧
        (n = 0 → ∀ k, m'.blocks k = m.blocks k) ∧
        (∀ bd od, dest = .ptr bd od → n ≠ 0 → ∀ k, k ≠ bd → m'.blocks k = m.blocks k)) := by
  intro m os args ht _ ha
  obtain ⟨rfl, hpre⟩ := ha
  have hdest_t : dest = .null ∨ ∃ b off, dest = .ptr b off := ht _ (List.Mem.head _)
  have hcast_ret : castVal m (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) dest = some dest :=
    castVal_ptr_self hdest_t
  dsimp only [GlUnistr.U32Cpy.sourceTU_fn_u32_cpy, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero,
    List.length_cons, List.length_nil]
  vc_unfold
  vc_unfold
  vc_unfold
  by_cases hn0 : n = 0
  · subst hn0
    vc_unfold
    refine ⟨(by intro h; cases h), trivial, ?_, ?_⟩
    · intro h; simp [cmpOrd, valIntNum, IntKind.usualArith, IntKind.bits, IntKind.signed] at h
    · intro _
      vc_unfold
      rcases hdest_t with rfl | ⟨bd, od, rfl⟩
      · exact ⟨(by intro h; cases h), rfl, fun h => absurd rfl h⟩
      · exact ⟨(by intro h; cases h), rfl, fun h => absurd rfl h⟩
  · have hpos : n.toNat > 0 := by
      rcases Nat.eq_zero_or_pos n.toNat with hz | hp'
      · exact absurd (BitVec.eq_of_toNat_eq hz) hn0
      · exact hp'
    rcases hpre with hzero | ⟨bd, od, bs, os_, rfl, rfl, hdis, ⟨bs', os', raw, us, hpeq1, hrd, _⟩, ⟨bd', od', hpeq2, hwr⟩⟩
    · exact absurd (congrArg UInt64.toBitVec hzero) hn0
    · injection hpeq1 with h1 h2; subst h1 h2
      injection hpeq2 with h1 h2; subst h1 h2
      change m.readBytes bs os_ (n.toNat * 4) = some raw at hrd
      change Libc.validWritableRange m bd od (n.toNat * 4) = true at hwr
      change Libc.ptrDisjointOrEq bd od bs os_ (n.toNat * 4) = true at hdis
      obtain ⟨blk_s, _, _, hlt_s, _⟩ := readBytes_spec hrd
      obtain ⟨blk_d, hbd, hperm_d, hin_d⟩ := validWritableRange_iff.mp hwr
      have hpd : ptrDiffLimit = 2 ^ 63 := rfl
      have hszlt : blk_s.size < 2 ^ 63 := by rw [← hpd]; exact blk_s.sizeLt
      have hmul_lt : n.toNat * 4 < 2 ^ 64 := by omega
      have hmul_bv : (n * 4#64).toNat = n.toNat * 4 := by
        simp [BitVec.toNat_mul, Nat.mod_eq_of_lt hmul_lt]
      vc_unfold
      refine ⟨(by intro h; cases h), trivial, ?_, fun h => absurd (h (by
        simp [cmpOrd, IntKind.usualArith, IntKind.rank, IntKind.signed, IntKind.bits]
        have hlt := n.isLt; omega)) (by decide)⟩
      intro _
      simp only [symbol, noEnum, hp, Option.map_some, memcpySpecs, VCGen.memcpySpec, CallSpec.of_ext]
      vc_unfold
      vc_unfold
      vc_unfold
      rw [hsz_u32]
      vc_unfold
      refine ⟨(by intro h; cases h), ?_⟩
      have hmul_step : ∀ (K : Val → CTy → Prop),
          K (.int .u64 (n * 4#64)) (.int .u64) →
          vcBinary strict prog.tags m .mul (.int .u64 n) (.int .u64)
            (.int .u64 (4#IntKind.u64.bits)) (.int .u64) K := by
        intro K hK
        unfold vcBinary
        have hbin : vcIntBinOp .mul .u64 n .u64 (4#IntKind.u64.bits) =
            (True, (.int .u64 (n * 4#64), .int .u64)) := by
          unfold vcIntBinOp valIntNum
          dsimp only
          have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
          rw [hua]
          simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
          refine Prod.ext (propext ⟨fun _ => trivial, fun _ h => by cases h⟩)
            (Prod.ext (congrArg (Val.int .u64) ?_) rfl)
          have h1 : BitVec.ofInt 64 (n.toNat : Int) = n := BitVec.eq_of_toNat_eq (by simp)
          have h4 : BitVec.ofInt 64 ((4#64).toNat : Int) = 4#64 := rfl
          rw [h1, h4]
          rfl
        change (vcIntBinOp .mul .u64 n .u64 (4#IntKind.u64.bits)).1 ∧
          K (vcIntBinOp .mul .u64 n .u64 (4#IntKind.u64.bits)).2.1
            (vcIntBinOp .mul .u64 n .u64 (4#IntKind.u64.bits)).2.2
        rw [hbin]; exact ⟨trivial, hK⟩
      refine hmul_step _ ?_
      have hco : coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false
          [(.ptr bd od, .ptr (.int .i8)), (.ptr bs os_, .ptr (.const_ (.int .i8))),
           (.int .u64 (n * 4#64), .int .u64)] =
          some [.ptr bd od, .ptr bs os_, .int .u64 (n * 4#64)] := by
        unfold coerceCallArgs
        have hc3 := castVal_int_self (m := m) (k := .u64) (ty := .int .u64) (bv := n * 4#64) rfl rfl
        simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, guard_true, pure, Pure.pure, bind, Option.bind, List.zip_cons_cons,
          List.zip_nil_right, List.mapM, List.mapM.loop, hc3,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        rfl
      rw [hco]
      refine ⟨⟨bd, bs, od, os_, n * 4#64, raw, rfl, by rwa [hmul_bv], by rwa [hmul_bv], by rwa [hmul_bv]⟩, ?_⟩
      intro rv m' os' post
      obtain ⟨bd1, bs1, od1, os1, n1, hargs, rfl, rfl, _, hother, hwr_post⟩ := post
      injection hargs with h1 h23; injection h1 with hbd1 hod1
      injection h23 with h2 h34; injection h2 with hbs1 hos1
      injection h34 with h3; injection h3 with _ hn1
      subst hbd1 hod1 hbs1 hos1 hn1
      obtain ⟨blk_d', hbd', hwa⟩ := hwr_post blk_d raw hbd (by rwa [hmul_bv])
      have hin_d' : Mem.inBounds blk_d' od (n.toNat * 4) = true := by
        unfold Mem.inBounds at hin_d ⊢
        rw [hwa.1.1]; exact hin_d
      have hwr' : WriteBuf m' (.ptr bd od) (n.toNat * 4) := by
        refine ⟨bd, od, rfl, ?_⟩
        unfold Libc.validWritableRange; rw [hbd']; dsimp only; rw [hwa.1.2.2.1, hperm_d, hin_d']; rfl
      obtain ⟨_, _, _, _, hraw_len⟩ := readBytes_spec hrd
      have hin_d_parts : 0 ≤ od.toInt ∧ od.toInt.toNat + n.toNat * 4 ≤ blk_d.size := by
        unfold Mem.inBounds at hin_d; simpa [Bool.and_eq_true] using hin_d
      have hrd_dest : m'.readBytes bd od (n.toNat * 4) = some raw := by
        have h := blockWrittenAt_readBytes hbd' hwa hin_d_parts.1 (by omega)
        rwa [hraw_len] at h
      refine ⟨⟨rfl, fun _ => ⟨bd, od, bs, os_, raw, rfl, rfl, hrd, hrd_dest, hwr'⟩⟩,
        fun h => absurd h hn0, fun bd2 od2 hpeq _ k hne => ?_⟩
      injection hpeq with hbd2 _; subst hbd2
      exact hother k hne

theorem u32_cpy_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ GlUnistr.U32Cpy.sourceTUContracts)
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
  change c ∈ [GlUnistr.U32Cpy.u32_cpy_contract] at hc
  rw [List.mem_singleton] at hc; subst hc
  change args.length = 3 at len
  obtain ⟨dest, src, nv, rfl⟩ : ∃ v1 v2 v3, args = [v1, v2, v3] := by
    cases args with | nil => simp at len | cons a tl => cases tl with | nil => simp at len | cons b tl2 => cases tl2 with | nil => simp at len | cons d tl3 => cases tl3 with | nil => exact ⟨a, b, d, rfl⟩ | cons _ _ => simp at len
  have htd := typed _ (List.Mem.head _)
  have hts := typed _ (List.Mem.tail _ (List.Mem.head _))
  have htn := typed _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  obtain ⟨n, rfl⟩ : ∃ bv : BitVec 64, nv = .int .u64 bv := htn
  have hm_none : prog.fns "memcpy" = none := by rw [link.2.1]; cbv
  have symbol : (prog.fnStatics "u32_cpy" ++ prog.globalEnv).lookup "memcpy" = none :=
    initProg_lookup_none _ _ init (by decide) (by decide) (by cbv)
  have fn : prog.fns "u32_cpy" = some GlUnistr.U32Cpy.sourceTU_fn_u32_cpy := by rw [link.2.1]; cbv
  have sig : prog.fnProtos "u32_cpy" = some (GlUnistr.U32Cpy.sourceTU_fn_u32_cpy.retTy,
      GlUnistr.U32Cpy.sourceTU_fn_u32_cpy.params.map (·.ty), false) := by rw [link.2.2.1]; cbv
  have call : ∃ s, callState prog env m os "u32_cpy" [dest, src, .int .u64 n] = some s := by
    unfold callState; rw [sig]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := call
  have wp := WPTerm.callState_of_vcFn (fn := GlUnistr.U32Cpy.sourceTU_fn_u32_cpy)
    fn sig rfl (erase_annotateCStmt {} _)
    (fun q h => by
      change q ∈ GlUnistr.U32Cpy.sourceTU_fn_u32_cpy.params at h
      simp only [GlUnistr.U32Cpy.sourceTU_fn_u32_cpy, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => by rw [h.1.1]; exact htd⟩)
    (fun m_in _ _ _ _ _ _ _ same h => by
      refine ⟨⟨h.1.1, fun hne => ?_⟩, fun hn0 k => (same k).trans (h.2.1 hn0 k),
        fun bd od hdp hne k hne_b => (same k).trans (h.2.2 bd od hdp hne k hne_b)⟩
      obtain ⟨bd, od, bs, os_, raw, rfl, rfl, hrd_s, hrd_d, ⟨bd', od', hpeq, hwr'⟩⟩ := h.1.2 hne
      rw [h.1.1] at hpeq
      injection hpeq with h1 h2; subst h1 h2
      refine ⟨bd, od, bs, os_, raw, rfl, rfl, hrd_s, ?_, bd, od, h.1.1, ?_⟩
      · rwa [readBytes_of_blocks_eq (same bd)]
      · exact validWritableRange_of_blocks_eq (same bd) hwr')
    (u32_cpy_body prog hm_none dest src n (by rw [link.2.2.1]; cbv) (by rw [link.1]; cbv) symbol
      (by rw [link.1]; cbv))
    rfl (fun pv h => by
      change pv ∈ GlUnistr.U32Cpy.sourceTU_fn_u32_cpy.params.zip [dest, src, .int .u64 n] at h
      simp only [GlUnistr.U32Cpy.sourceTU_fn_u32_cpy, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact htd
      · exact hts
      · exact ⟨n, rfl⟩)
    ⟨rfl, pre⟩ hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨hpost, hzero, hother⟩ := wp.post hr
  refine ⟨by rw [hpost.1]; exact htd, hpost, ?_⟩
  by_cases hn0 : n = 0
  · exact FramePreserved.of_unchanged fun k _ => hzero hn0 k
  · rcases pre with hz | ⟨bd0, od0, _, _, rfl, _, _, _, ⟨bd, od, hpeq, hwr⟩⟩
    · exact absurd (congrArg UInt64.toBitVec hz) hn0
    · injection hpeq with h1 h2; subst bd0 od0
      obtain ⟨blk, hbd, _, _⟩ := validWritableRange_iff.mp hwr
      refine ⟨?_, ?_⟩
      · intro k _ hout
        apply hother bd od rfl hn0
        rintro rfl
        exact hout ⟨.ptr k od, List.Mem.head _, rfl⟩
      · intro k blk' habs hpres _
        have hne : k ≠ bd := by rintro rfl; rw [hbd] at habs; cases habs
        rw [hother bd od rfl hn0 k hne, habs] at hpres; cases hpres

end VCGenProofs

section MemeqProof

open C99.Logic SepLogic.PCM Libidn2.Proof.PCM Libidn2.Proof.LoopFreeTerm

/-! ## 4. `memeq` (`gl/string.c`) via `SepLogic.PCM` + `frameHalfPCM` -/

private def memcmpExt : ExtHandler := restrictExt Libc.ExtStep ["memcmp"]

private theorem extOk_memcmp_mem_eq {args m os ret m' os'}
    (hok : Libc.ExtOk "memcmp" args m os ret m' os') : m' = m := by
  have h : ∀ {fn argsA mA osA retA mB osB},
      Libc.ExtOk fn argsA mA osA retA mB osB → fn = "memcmp" → mB = mA := by
    intro fn argsA mA osA retA mB osB hext
    cases hext
    case memcmp_ok => intro _; rfl
    all_goals (intro hfn; first | exact absurd hfn (by decide) | (subst hfn; rcases ‹_ ∨ _› with h | h <;> exact absurd h (by decide)))
  exact h hok rfl

private theorem memcmpExt_oob : ExtOOBPreserved memcmpExt := by
  intro sym args m os ret m' os' h
  unfold memcmpExt restrictExt at h
  split at h
  · next hmem =>
    simp only [List.mem_singleton] at hmem; subst hmem
    have hm := extOk_memcmp_mem_eq h; subst m'
    exact MemOOBPreserved.refl m
  · cases h

private theorem memcmpExt_newBlocksOk : ExtNewBlocksOk memcmpExt (fun _ => False) := by
  intro sym args m os ret m' os' h b blk hpres
  unfold memcmpExt restrictExt at h
  split at h
  · next hmem =>
    simp only [List.mem_singleton] at hmem; subst hmem
    have hm := extOk_memcmp_mem_eq h; subst hm
    exact Or.inl ⟨blk, hpres, rfl, rfl⟩
  · cases h

private theorem readBytes_of_frameHalf {m0 m1 : Mem} {b : BlockId} {off : Int64} {n : Nat}
    {raw : List MemByte} {Q : PProp}
    (hrd : m0.readBytes b off n = some raw)
    (hs : PCMSt m1 Q (frameHalfPCM m0 (fun _ => False))) :
    m1.readBytes b off n = some raw := by
  unfold Mem.readBytes at hrd ⊢
  cases hb : m0.blocks b with
  | none => rw [hb] at hrd; cases hrd
  | some blk =>
    rw [hb] at hrd
    simp only [bind, Option.bind] at hrd
    cases hin : Mem.inBounds blk off n with
    | false => rw [hin] at hrd; simp [guard] at hrd
    | true =>
      rw [hin] at hrd
      simp only [guard_true, pure, Pure.pure, Option.some.injEq] at hrd
      obtain ⟨blk', hb', hbm, hbytes⟩ := frameHalf_bytes hs b blk hb (fun h => h)
      have hsz : blk'.size = blk.size := congrArg BlockMeta.size hbm
      have hin' : Mem.inBounds blk' off n = true := by
        unfold Mem.inBounds at hin ⊢; rw [hsz]; exact hin
      have hin_parts : 0 ≤ off.toInt ∧ off.toInt.toNat + n ≤ blk.size := by
        unfold Mem.inBounds at hin; simpa [Bool.and_eq_true] using hin
      rw [hb']
      simp only [hin', guard_true, pure, Pure.pure, bind, Option.bind, Option.some.injEq]
      rw [← hrd]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range]
      exact hbytes (off.toInt.toNat + i) (by omega)

private theorem extOk_memcmp_inv {b1 b2 : BlockId} {o1 o2 : Int64} {n : BitVec 64}
    {m : Mem} {os : OSState} {ret : Val} {m' : Mem} {os' : OSState}
    (hok : Libc.ExtOk "memcmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os ret m' os') :
    ∃ (n0 : Nat) (raw1 raw2 : List MemByte) (bs1 bs2 : List UInt8),
      BitVec.ofNat 64 n0 = n ∧ m' = m ∧ os' = os ∧
      m.readBytes b1 o1 n0 = some raw1 ∧ Libc.allConcreteBytes raw1 = some bs1 ∧
      m.readBytes b2 o2 n0 = some raw2 ∧ Libc.allConcreteBytes raw2 = some bs2 ∧
      ret = .int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt) := by
  have h : ∀ {fn args mA osA retA mB osB}, Libc.ExtOk fn args mA osA retA mB osB →
      fn = "memcmp" → args = [.ptr b1 o1, .ptr b2 o2, .int .u64 n] →
      ∃ (n0 : Nat) (raw1 raw2 : List MemByte) (bs1 bs2 : List UInt8),
        BitVec.ofNat 64 n0 = n ∧ mB = mA ∧ osB = osA ∧
        mA.readBytes b1 o1 n0 = some raw1 ∧ Libc.allConcreteBytes raw1 = some bs1 ∧
        mA.readBytes b2 o2 n0 = some raw2 ∧ Libc.allConcreteBytes raw2 = some bs2 ∧
        retA = .int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt) := by
    intro fn args mA osA retA mB osB hext
    cases hext
    case memcmp_ok b1' b2' o1' o2' n0 raw1 raw2 bs1 bs2 hc1 hc2 hr1 hr2 =>
      intro _ hargs
      injection hargs with h0 h12; injection h0 with hb1 ho1
      injection h12 with h1 h23; injection h1 with hb2 ho2
      injection h23 with h2; injection h2 with _ hn
      subst hb1 ho1 hb2 ho2
      exact ⟨n0, raw1, raw2, bs1, bs2, hn, rfl, rfl, hr1, hc1, hr2, hc2, rfl⟩
    all_goals (intro hfn _; first | exact absurd hfn (by decide) | (subst hfn; rcases ‹_ ∨ _› with h | h <;> exact absurd h (by decide)))
  exact h hok rfl rfl

private theorem memeq_not_eval (c : Int32) :
    evalUnary .logNot (.int .i32 c.toBitVec) =
      some (Val.int .i32 (if c = 0 then 1 else 0), CTy.int .i32) := by
  rcases c with ⟨⟨bv⟩⟩
  by_cases hb : bv = 0#32
  · subst hb; rfl
  · have hne : bv.toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq h)
    have hne_c : ¬ (Int32.ofUInt32 ⟨bv⟩ = 0) := fun h => hb (by cases h; rfl)
    simp [evalUnary, isTruthy, hne_c]
    intro h0; exact absurd h0 hne

private theorem memeq_body_frameHalf {prog : Prog} {n : Nat}
    {m0 m : Mem} {os : OSState} {env : Env} {blks : List BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {b1 b2 : BlockId} {o1 o2 : Int64} {len : BitVec 64}
    {raw1 raw2 : List MemByte} {bs1 bs2 : List UInt8}
    (hr1 : m0.readBytes b1 o1 len.toNat = some raw1) (hc1 : Libc.allConcreteBytes raw1 = some bs1)
    (hr2 : m0.readBytes b2 o2 len.toNat = some raw2) (hc2 : Libc.allConcreteBytes raw2 = some bs2)
    (hnone : prog.fns "memcmp" = none)
    (hp_mc : prog.fnProtos "memcmp" =
      some (.int .i32, [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false))
    (hnoEnum : enumConst? prog.tags "memcmp" = none)
    (hsym : (prog.fnStatics "memeq" ++ prog.globalEnv).lookup "memcmp" = none)
    (hpre : PCMSt m pemp (frameHalfPCM m0 (fun _ => False)))
    (hk : ∀ rv m' os',
      PCMSt m' ⌜rv = .int .u8 (if Libc.memcmpBytes bs1 bs2 = 0 then 1 else 0)⌝
        (frameHalfPCM m0 (fun _ => False)) →
      WP prog strict memcmpExt n
        (.running (.expr (.ret (.rval rv .bool) fs) ctx []) env blks m' os' k) Φ) :
    (∃ callEnv callBlks m1,
      pushCallParams prog.tags m (fun _ => 0) 0
        (Gl.String.sourceTU_fn_memeq.params.zip
          ([.ptr b1 o1, .ptr b2 o2, .int .u64 len].take Gl.String.sourceTU_fn_memeq.params.length))
        (prog.fnStatics "memeq" ++ prog.globalEnv) [] = some (callEnv, callBlks, m1)) ∧
    ∀ base callEnv callBlks m1,
      pushCallParams prog.tags m base 0
        (Gl.String.sourceTU_fn_memeq.params.zip
          ([.ptr b1 o1, .ptr b2 o2, .int .u64 len].take Gl.String.sourceTU_fn_memeq.params.length))
        (prog.fnStatics "memeq" ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) →
      WP prog strict memcmpExt n
        (.running (.stmt Gl.String.sourceTU_fn_memeq.body) callEnv callBlks m1 os
          (.callFrame env blks .bool Gl.String.sourceTU_fn_memeq.body fs ctx k)) Φ := by
  have hpc : ParamsCanon
      (Gl.String.sourceTU_fn_memeq.params.zip
        ([.ptr b1 o1, .ptr b2 o2, .int .u64 len].take Gl.String.sourceTU_fn_memeq.params.length)) := by
    dsimp only [Gl.String.sourceTU_fn_memeq, List.length_cons, List.length_nil,
      List.take_succ_cons, List.take_zero, List.zip_cons_cons, List.zip_nil_right]
    exact ⟨⟨.ptr, rfl, trivial⟩, ⟨.ptr, rfl, trivial⟩, ⟨.int .u64, rfl, rfl⟩, trivial⟩
  obtain ⟨hwit, hpush_inv⟩ := pushCallParams_pcm (tags := prog.tags) (idx := 0)
    (env0 := prog.fnStatics "memeq" ++ prog.globalEnv) (blks0 := []) hpc hpre
  refine ⟨hwit, fun base callEnv callBlks m1 hpush => ?_⟩
  obtain ⟨newBlks, rfl, rfl, hSlots⟩ := hpush_inv base callEnv callBlks m1 hpush
  dsimp only [Gl.String.sourceTU_fn_memeq, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.zip_cons_cons, List.zip_nil_right] at hSlots ⊢
  rcases newBlks with _ | ⟨b_s1, _ | ⟨b_s2, _ | ⟨b_n, _ | _⟩⟩⟩
  · dsimp only [ParamSlots] at hSlots
    exact False.elim hSlots.elim_pure_left.1
  · dsimp only [ParamSlots] at hSlots
    exact False.elim ((hSlots.conseq (psep_emp_right _).mp).conseq (psep_comm _ _).mp).elim_pure_left.1
  · dsimp only [ParamSlots] at hSlots
    exact False.elim (((hSlots.conseq (psep_emp_right _).mp).conseq (psep_assoc _ _ _).mpr).conseq (psep_comm _ _).mp).elim_pure_left.1
  · simp only [ParamSlots, List.zip_cons_cons, List.zip_nil_right, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.append_nil] at hSlots ⊢
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    have hlu_mc : List.lookup "memcmp"
        (("__n", b_n, CTy.typedef "size_t" (CTy.int IntKind.u64)) ::
          ("__s2", b_s2, CTy.void.const_.ptr) ::
            ("__s1", b_s1, CTy.void.const_.ptr) :: (prog.fnStatics "memeq" ++ prog.globalEnv)) = none := by
      simp [List.lookup, hsym]
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hlu_mc, hnoEnum, hp_mc]; rfl) ?_
    refine WP.of_exprPure rfl ?_
    have hslot_s1 : PCMSt m1
        (StackSlot prog.tags b_s1 (.ptr (.const_ .void)) (.ptr b1 o1) ∗
         (StackSlot prog.tags b_s2 (.ptr (.const_ .void)) (.ptr b2 o2) ∗
          StackSlot prog.tags b_n (.typedef "size_t" (.int .u64)) (.int .u64 len)))
        (frameHalfPCM m0 (fun _ => False)) := hSlots.conseq (by pcm_cancel)
    refine WP.read_var_stackSlot rfl rfl rfl (by rfl) hslot_s1 ?_
    intro _
    refine WP.of_exprPure rfl ?_
    have hslot_s2 : PCMSt m1
        (StackSlot prog.tags b_s2 (.ptr (.const_ .void)) (.ptr b2 o2) ∗
         (StackSlot prog.tags b_s1 (.ptr (.const_ .void)) (.ptr b1 o1) ∗
          StackSlot prog.tags b_n (.typedef "size_t" (.int .u64)) (.int .u64 len)))
        (frameHalfPCM m0 (fun _ => False)) := hSlots.conseq (by pcm_cancel)
    refine WP.read_var_stackSlot rfl rfl rfl (by rfl) hslot_s2 ?_
    intro _
    refine WP.of_exprPure rfl ?_
    have hslot_n : PCMSt m1
        (StackSlot prog.tags b_n (.typedef "size_t" (.int .u64)) (.int .u64 len) ∗
         (StackSlot prog.tags b_s1 (.ptr (.const_ .void)) (.ptr b1 o1) ∗
          StackSlot prog.tags b_s2 (.ptr (.const_ .void)) (.ptr b2 o2)))
        (frameHalfPCM m0 (fun _ => False)) := hSlots.conseq (by pcm_cancel)
    refine WP.read_var_stackSlot rfl rfl rfl (by rfl) hslot_n ?_
    intro _
    have hco_mc : coerceCallArgs m1 [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false
        [(.ptr b1 o1, (CTy.ptr (.const_ .void)).decay), (.ptr b2 o2, (CTy.ptr (.const_ .void)).decay),
         (.int .u64 len, (CTy.typedef "size_t" (.int .u64)).decay)] =
        some [.ptr b1 o1, .ptr b2 o2, .int .u64 len] := by
      unfold coerceCallArgs
      have hc3 := castVal_int_self (m := m1) (k := .u64) (ty := .typedef "size_t" (.int .u64)) (bv := len) rfl rfl
      simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        guard_true, pure, Pure.pure, bind, Option.bind, List.zip_cons_cons, List.zip_nil_right,
        List.mapM, List.mapM.loop, hc3,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rfl
    have hr1' := readBytes_of_frameHalf hr1 hSlots
    have hr2' := readBytes_of_frameHalf hr2 hSlots
    have hok_wit : Libc.ExtOk "memcmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 len] m1 os
        (.int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt)) m1 os := by
      have hbv : BitVec.ofNat 64 len.toNat = len := by simp
      have h := Libc.ExtOk.memcmp_ok b1 b2 o1 o2 len.toNat raw1 raw2 bs1 bs2 m1 os hr1' hc1 hr2' hc2
      rwa [hbv] at h
    have hnoub : ¬ memcmpExt "memcmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 len] m1 os .ub := by
      intro hub
      unfold memcmpExt restrictExt at hub
      simp only [List.mem_singleton, ↓reduceIte] at hub
      exact hub ⟨_, _, _, hok_wit⟩
    refine WP.of_call_ext rfl hnone rfl hco_mc hnoub ?_
    intro ret_mc m_after os_after hext
    unfold memcmpExt restrictExt at hext
    simp only [List.mem_singleton, ↓reduceIte] at hext
    obtain ⟨n0, raw1', raw2', bs1', bs2', hn0, hm_eq, hos_eq, hr1a, hc1a, hr2a, hc2a, hret_eq⟩ :=
      extOk_memcmp_inv hext
    subst m_after os_after ret_mc
    obtain ⟨_, _, _, hlt0, _⟩ := VCGen.readBytes_spec hr1a
    have hpd : ptrDiffLimit = 2 ^ 63 := rfl
    have hn_eq : len.toNat = n0 := by
      have h := congrArg BitVec.toNat hn0
      simp only [BitVec.toNat_ofNat] at h
      have hlt64 : n0 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64] at h; exact h.symm
    subst hn_eq
    rw [hr1'] at hr1a; injection hr1a with hr1a; subst hr1a
    rw [hc1] at hc1a; injection hc1a with hc1a; subst hc1a
    rw [hr2'] at hr2a; injection hr2a with hr2a; subst hr2a
    rw [hc2] at hc2a; injection hc2a with hc2a; subst hc2a
    have hbv_eq : BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt = (Libc.memcmpBytes bs1 bs2).toBitVec := by
      rcases Libc.memcmpBytes bs1 bs2 with ⟨⟨bv⟩⟩
      exact BitVec.ofInt_toInt
    rw [hbv_eq]
    have hnot := memeq_not_eval (Libc.memcmpBytes bs1 bs2)
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; rw [hnot]; rfl) ?_
    have hfree : PCMSt (m1.freeStack ([] ++ [b_n, b_s2, b_s1])) pemp (frameHalfPCM m0 (fun _ => False)) := by
      rw [List.nil_append]
      have ha : PCMSt m1
          ((StackOwned [b_n] ∗ pexists fun bm => BlockInfo b_n bm) ∗
           ((StackOwned [b_s1] ∗ pexists fun bm => BlockInfo b_s1 bm) ∗
            (StackOwned [b_s2] ∗ pexists fun bm => BlockInfo b_s2 bm)))
          (frameHalfPCM m0 (fun _ => False)) :=
        hslot_n.conseq (psep_mono StackSlot.to_stackOwned
          (psep_mono StackSlot.to_stackOwned StackSlot.to_stackOwned))
      have hb : PCMSt m1
          (((pexists fun bm => BlockInfo b_n bm) ∗
            (pexists fun bm => BlockInfo b_s2 bm) ∗
            (pexists fun bm => BlockInfo b_s1 bm)) ∗
           (StackOwned [b_n, b_s2, b_s1] ∗ pemp))
          (frameHalfPCM m0 (fun _ => False)) := by
        refine ha.conseq ?_
        simp only [StackOwned_cons, StackOwned_nil]
        pcm_cancel
      exact PCMSt.freeStackList hb.drop_left
    have hcast_bool : castVal m1 .bool (.int .i32 (if Libc.memcmpBytes bs1 bs2 = 0 then 1 else 0)) =
        some (.int .u8 (if Libc.memcmpBytes bs1 bs2 = 0 then 1 else 0)) := by
      by_cases hc : Libc.memcmpBytes bs1 bs2 = 0 <;> simp [hc] <;> rfl
    refine WP.return_val_pcm rfl rfl hcast_bool rfl hfree fun hfr =>
      hk _ _ _ (PCMSt.intro_pure_only rfl hfr)
  · simp only [ParamSlots, List.zip_nil_left] at hSlots
    have hfalse : PCMSt m1
        (⌜False⌝ ∗
          (StackSlot prog.tags b_s1 (.ptr (.const_ .void)) (.ptr b1 o1) ∗
           StackSlot prog.tags b_s2 (.ptr (.const_ .void)) (.ptr b2 o2) ∗
           StackSlot prog.tags b_n (.typedef "size_t" (.int .u64)) (.int .u64 len)))
        (frameHalfPCM m0 (fun _ => False)) := hSlots.conseq (by pcm_cancel)
    exact False.elim hfalse.elim_pure_left.1

theorem memeq_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ Gl.String.sourceTUContracts)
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
  have link := VCGen.Call.initProg_progOfTUs init
  change c ∈ [Gl.String.memeq_contract] at hc
  rw [List.mem_singleton] at hc; subst hc
  change args.length = 3 at len
  obtain ⟨s1, s2, nv, rfl⟩ : ∃ v1 v2 v3, args = [v1, v2, v3] := by
    cases args with | nil => simp at len | cons a tl => cases tl with | nil => simp at len | cons b tl2 => cases tl2 with | nil => simp at len | cons d tl3 => cases tl3 with | nil => exact ⟨a, b, d, rfl⟩ | cons _ _ => simp at len
  obtain ⟨n_bv, rfl⟩ : ∃ bv : BitVec 64, nv = .int .u64 bv :=
    typed _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  obtain ⟨⟨b1, o1, raw1, bs1, rfl, hr1, hc1⟩, ⟨b2, o2, raw2, bs2, rfl, hr2, hc2⟩⟩ := pre
  have hfn : prog.fns "memeq" = some Gl.String.sourceTU_fn_memeq := by rw [link.2.1]; cbv
  have hp : prog.fnProtos "memeq" =
      some (.bool, [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false) := by
    rw [link.2.2.1]; cbv
  have hnone : prog.fns "memcmp" = none := by rw [link.2.1]; cbv
  have hp_mc : prog.fnProtos "memcmp" =
      some (.int .i32, [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false) := by
    rw [link.2.2.1]; cbv
  have hnoEnum : enumConst? prog.tags "memcmp" = none := by rw [link.1]; cbv
  have hsym : (prog.fnStatics "memeq" ++ prog.globalEnv).lookup "memcmp" = none :=
    initProg_lookup_none _ _ init (by decide) (by decide) (by cbv)
  have hcall : ∃ s, callState prog env m os "memeq" [.ptr b1 o1, .ptr b2 o2, .int .u64 n_bv] = some s := by
    unfold callState; rw [hp]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hcall
  have hd := callState_stepDet (cfg := strict) hp hs
  have hnot_ub : ¬ s.isUB = true := by
    intro h
    cases s with
    | ub => have hstep : stepDet prog strict .ub = none := rfl; rw [hstep] at hd; cases hd
    | _ => cases h
  have hnot_ret : ∀ v m' os', s = .returned v m' os' →
      PCMSt m' pemp (frameHalfPCM m (fun _ => False)) ∧
      ValHasCTy .bool v ∧ v = .int .u8 (if Libc.memcmpBytes bs1 bs2 = 0 then 1 else 0) := by
    rintro v m' os' rfl; dsimp only [stepDet] at hd; cases hd
  have hwp : ∀ k, WP prog strict memcmpExt k s fun rv m' _ =>
      PCMSt m' pemp (frameHalfPCM m (fun _ => False)) ∧
      ValHasCTy .bool rv ∧
      rv = .int .u8 (if Libc.memcmpBytes bs1 bs2 = 0 then 1 else 0) := by
    intro k
    cases k with
    | zero => exact ⟨hnot_ub, hnot_ret⟩
    | succ j =>
      have hco : coerceCallArgs m [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false
          [(.ptr b1 o1, .void), (.ptr b2 o2, .void), (.int .u64 n_bv, .void)] =
          some [.ptr b1 o1, .ptr b2 o2, .int .u64 n_bv] := by
        unfold coerceCallArgs
        have hc3 := castVal_int_self (m := m) (k := .u64) (ty := .typedef "size_t" (.int .u64)) (bv := n_bv) rfl rfl
        simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          guard_true, pure, Pure.pure, bind, Option.bind, List.zip_cons_cons, List.zip_nil_right,
          List.mapM, List.mapM.loop, hc3, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append]
        rfl
      obtain ⟨hwit, hbody⟩ := memeq_body_frameHalf (n := j) (env := env) (blks := [])
        (fs := []) (ctx := .returnVal) (k := .stop .bool)
        (Φ := fun rv m' _ =>
          PCMSt m' pemp (frameHalfPCM m (fun _ => False)) ∧
          ValHasCTy .bool rv ∧
          rv = .int .u8 (if Libc.memcmpBytes bs1 bs2 = 0 then 1 else 0))
        hr1 hc1 hr2 hc2 hnone hp_mc hnoEnum hsym
        (of_frameHalf_emp m (fun _ => False))
        (fun rv m' os' hpost => by
          obtain ⟨_, ⟨rfl, rfl⟩, hholds⟩ := hpost
          have hfs : m'.freeStack [] = m' := C99.Logic.freeStack_nil m'
          refine WP.of_det (s' := .returned (.int .u8 (if Libc.memcmpBytes bs1 bs2 = 0 then 1 else 0)) m' os') ?_ (WP.ret ?_)
          · unfold stepDet
            by_cases hc : Libc.memcmpBytes bs1 bs2 = 0 <;>
              (simp [hc, Cont.topRetTy, CTy.isVoid, unwindReturn, hfs]; rfl)
          · exact ⟨⟨Heaplet.empty, rfl, hholds⟩, trivial, rfl⟩)
      refine ⟨hnot_ub, hnot_ret, ?_⟩
      intro s' hstep
      obtain ⟨base, callEnv, callBlks, m1, hpush, rfl⟩ :=
        step_call_internal_inv hd hfn (by decide +kernel) hco hwit hstep
      exact hbody base callEnv callBlks m1 hpush
  obtain ⟨hsafeE, hpostE⟩ := adequacy_frameHalf_call hd memcmpExt_oob memcmpExt_newBlocksOk hwp
  have hsafe : Safe prog strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeE
  have htot_mc : ∀ args' m' os', ∃ out, Libc.ExtStep "memcmp" args' m' os' out := by
    intro args' m' os'
    by_cases h : ∃ ret m'' os'', Libc.ExtOk "memcmp" args' m' os' ret m'' os''
    · obtain ⟨ret, m'', os'', hok⟩ := h; exact ⟨.ok ret m'' os'', hok⟩
    · exact ⟨.ub, h⟩
  have hterm : TerminatesSafely prog strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (· == "memcmp") hd hfn rfl
      (fun p hp_m => by
        change p ∈ Gl.String.sourceTU_fn_memeq.params at hp_m
        simp only [Gl.String.sourceTU_fn_memeq, List.mem_cons, List.not_mem_nil, or_false] at hp_m
        rcases hp_m with rfl | rfl | rfl <;> rfl)
      (fun g hg => by
        have hgeq : g = "memcmp" := beq_iff_eq.mp hg; subst hgeq; exact hsym)
      (fun g hg => by
        have hgeq : g = "memcmp" := beq_iff_eq.mp hg; subst hgeq; exact hnoEnum)
      (fun g hg => by
        have hgeq : g = "memcmp" := beq_iff_eq.mp hg; subst hgeq
        intro s' fnTy argVals fs ctx env blks m' os' k hd' hsafe'
        exact calleeTerminates_ext hnone htot_mc hd' hsafe')
      hsafe
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  have hstarE := PCM.star_restrict_of_star hsafeE hstar
  obtain ⟨_, ⟨ht, hrv⟩, hfr⟩ := hpostE rv m' os' hstarE
  exact ⟨ht, ⟨b1, o1, b2, o2, raw1, raw2, bs1, bs2, rfl, rfl, hr1, hc1, hr2, hc2, hrv⟩, hfr⟩

end MemeqProof

end Libidn2.Proof.LibcWrappers
