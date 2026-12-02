import C99.Proof.InitNames
import Libidn2.Proof.LoopFreeTerm

/-!
# Shared Linking, PCM & Concrete-Memory Helpers for `Libidn2`
-/

namespace Libidn2.Proof.Common

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Libidn2.Spec Libidn2.Proof.PCM Libidn2.Proof.LoopFreeTerm

/-! ## 1. Standard Program Setup (`initProg Libidn2.contractedFiles`) -/

set_option maxRecDepth 2000000 in
theorem initProg_exists :
    ∃ gb sb str eb prog env m0 os0,
      initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, _, _, _, _, by cbv⟩

theorem int64_ofNat_toInt_lt {n : Nat} (hlt : n < ptrDiffLimit) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  have hlt' : n < 2 ^ 63 := hlt
  change (BitVec.ofInt 64 (n : Int)).toInt = (n : Int)
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have h1 : (n : Int) % (2 ^ 64 : Nat) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]; split <;> omega

theorem castVal_int_self {m : Mem} {k : IntKind} {bv : BitVec k.bits} {ty : CTy}
    (hk : ty.unqual.intKind? = some k) (hnv : ty.unqual.isVoid = false) :
    castVal m ty (.int k bv) = some (.int k bv) := by
  unfold castVal
  simp only [hnv, Bool.false_eq_true, ↓reduceIte, hk]
  congr 1; unfold ofIntCast; congr 1
  cases hk_s : k.signed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact BitVec.ofInt_natCast k.bits bv.toNat |>.trans (by simp)
  · exact BitVec.ofInt_toInt

theorem castVal_bool_u8 {m : Mem} {b : Bool} :
    castVal m .bool (.int .u8 (if b then 1 else 0)) = some (.int .u8 (if b then 1 else 0)) := by
  cases b <;> rfl

theorem castVal_ptr_self {m : Mem} {el : CTy} {v : Val}
    (hv : v = .null ∨ ∃ b off, v = .ptr b off) :
    castVal m (.ptr el) v = some v := by
  rcases hv with rfl | ⟨b, off, rfl⟩ <;> rfl

theorem coerceCallArgs_one {m : Mem} {ty : CTy} {v : Val}
    (hcast : castVal m ty v = some v) :
    coerceCallArgs m [ty] false [(v, .void)] = some [v] := by
  unfold coerceCallArgs
  simp only [List.length_singleton, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, guard, pure,
    Pure.pure, bind, Option.bind, List.zip_cons_cons, List.zip_nil_right, List.mapM, List.mapM.loop,
    hcast, List.reverse_cons, List.reverse_nil, List.nil_append]

/-! ## 2. `SepLogic.PCM` Adequacy Helpers for `StatelessSafety` -/

theorem callState_stepDet {prog : Prog} {cfg : PointerConfig} {env : Env} {m : Mem} {os : OSState}
    {sym : String} {rt : CTy} {ptys : List CTy} {args : List Val} {s : RunState}
    (hp : prog.fnProtos sym = some (rt, ptys, false))
    (hs : callState prog env m os sym args = some s) :
    stepDet prog cfg s =
      some (.callFn sym (.fnPtr rt ptys false) (args.map (·, .void)) [] .returnVal env [] m os (.stop rt)) := by
  unfold callState at hs
  rw [hp] at hs
  cases hrev : args.reverse with
  | nil =>
    rw [hrev] at hs; injection hs with hs; subst hs
    have hnil : args = [] := by
      have := congrArg List.reverse hrev; simpa using this
    subst hnil; rfl
  | cons last revInit =>
    rw [hrev] at hs; injection hs with hs; subst hs
    have hargs : args = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev; simpa using this
    unfold stepDet
    simp [hargs]

/-- Run a single-call `WP` over `emptyExt` with `frameHalfPCM m allowed`, lift to `Libc.ExtStep`,
and automatically derive `Safe`, `TerminatesSafely`, `Post`, and `FramePreserved`! -/
theorem stateless_of_pcm_frameHalf
    {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {sym : String} {fn : FnDef} {args : List Val} {rt : CTy}
    {allowed : BlockSet} {Q : Val → PProp} {P : Val → Mem → Prop}
    (hfn : prog.fns sym = some fn)
    (hp : prog.fnProtos sym = some (rt, fn.params.map (·.ty), false))
    (hbody : stmtOk (fun _ => false) fn.body = true)
    (hwp : ∀ n s, callState prog env m os sym args = some s →
      WP prog strict emptyExt n s fun rv m' _ =>
        PCMSt m' (Q rv) (frameHalfPCM m allowed) ∧ ValHasCTy rt rv ∧ P rv m') :
    ∃ s, callState prog env m os sym args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy rt rv ∧ P rv m' ∧ FramePreserved m m' allowed := by
  have hcall : ∃ s, callState prog env m os sym args = some s := by
    unfold callState; rw [hp]
    cases args.reverse <;> exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hcall
  have hd := callState_stepDet (cfg := strict) hp hs
  obtain ⟨hsafeE, hpostE⟩ := adequacy_frameHalf_call hd emptyExt_oob (emptyExt_newBlocksOk allowed)
    (fun n => hwp n s hs)
  have hsafe : Safe prog strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeE
  have hterm : TerminatesSafely prog strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn hbody
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) hsafe
  refine ⟨s, hs, hsafe, hterm, ?_⟩
  intro rv m' os' hstar
  have hstarE := PCM.star_restrict_of_star hsafeE hstar
  obtain ⟨_, ⟨ht, hP⟩, hfr⟩ := hpostE rv m' os' hstarE
  exact ⟨ht, hP, hfr⟩

/-! ## 3. Byte-Slice / Concrete Memory Bridges -/

theorem allConcreteBytes_map_byte (bs : List UInt8) :
    Libc.allConcreteBytes (bs.map MemByte.byte) = some bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih => simp [Libc.allConcreteBytes, ih]

theorem allConcreteBytes_eq_map {rs : List MemByte} {us : List UInt8}
    (h : Libc.allConcreteBytes rs = some us) :
    rs = us.map MemByte.byte := by
  induction rs generalizing us with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases x with
    | byte u =>
      simp only [Libc.allConcreteBytes, bind, Option.bind, pure, Pure.pure] at h
      cases htl : Libc.allConcreteBytes xs with
      | none => rw [htl] at h; cases h
      | some tl =>
        rw [htl] at h; injection h with h; subst h; rw [ih htl]; rfl
    | undef => cases h
    | ptrFrag _ _ => cases h
    | fnFrag _ _ => cases h

theorem readBytes_allConcrete_to_bytes {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    {raw : List MemByte} {bs : List UInt8}
    (hrd : m.readBytes b off n = some raw)
    (hcc : Libc.allConcreteBytes raw = some bs) :
    bs.length = n ∧ raw = bs.map MemByte.byte ∧
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt + n ≤ blk.size ∧
      ∀ i (hi : i < bs.length), blk.bytes (off.toInt.toNat + i) = .byte bs[i] := by
  have hraw := allConcreteBytes_eq_map hcc
  unfold Mem.readBytes at hrd
  cases hb : m.blocks b with
  | none => rw [hb] at hrd; cases hrd
  | some blk =>
    rw [hb] at hrd
    simp only [bind, Option.bind] at hrd
    cases hin : Mem.inBounds blk off n with
    | false => rw [hin] at hrd; simp [guard] at hrd
    | true =>
      rw [hin] at hrd
      simp only [guard, pure, Pure.pure, ↓reduceIte, Option.some.injEq] at hrd
      unfold Mem.inBounds at hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨hlo, hhi⟩ := hin
      have hlen : raw.length = n := by rw [← hrd]; simp
      have hbslen : bs.length = n := by rw [hraw, List.length_map] at hlen; exact hlen
      refine ⟨hbslen, hraw, blk, rfl, hlo, by omega, ?_⟩
      intro i hi
      have hi_raw : i < raw.length := by omega
      have h1 : raw[i]'hi_raw = blk.bytes (off.toInt.toNat + i) := by
        simp [← hrd]
      have h2 : raw[i]'hi_raw = .byte bs[i] := by
        simp [hraw]
      rw [← h1, h2]

theorem pcmSt_readBytes_ro {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    {raw : List MemByte}
    (hrd : m.readBytes b off n = some raw) :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt + n ≤ blk.size ∧
      raw.length = n ∧
      PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b off.toInt.toNat Frac.half raw)
        (frameHalfPCM m (fun _ => False)) := by
  unfold Mem.readBytes at hrd
  cases hb : m.blocks b with
  | none => rw [hb] at hrd; cases hrd
  | some blk =>
    rw [hb] at hrd
    simp only [bind, Option.bind] at hrd
    cases hin : Mem.inBounds blk off n with
    | false => rw [hin] at hrd; simp [guard] at hrd
    | true =>
      rw [hin] at hrd
      simp only [guard, pure, Pure.pure, ↓reduceIte, Option.some.injEq] at hrd
      unfold Mem.inBounds at hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨hlo, hhi⟩ := hin
      have hlen : raw.length = n := by rw [← hrd]; simp
      have hslice : Heaplet.ValidIn m (Heaplet.bytesSlice b off.toInt.toNat Frac.half raw) := by
        refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
        intro x i q v e
        simp only [Heaplet.bytesSlice] at e
        split at e
        · next hc =>
          obtain ⟨rfl, h1, h2⟩ := hc
          injection e with hqv; simp only [Prod.mk.injEq] at hqv; obtain ⟨_, hv⟩ := hqv
          refine ⟨blk, hb, by omega, ?_⟩
          rw [← hv]; simp only [← hrd, List.getElem_map, List.getElem_range]
          congr 1; omega
        · cases e
      have hcF : Heaplet.Compat (Heaplet.bytesSlice b off.toInt.toNat Frac.half raw)
          (frameHalfPCM m (fun _ => False)) := by
        refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
        intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
        simp only [Heaplet.bytesSlice] at e1
        split at e1
        · next hc =>
          obtain ⟨rfl, h1, h2⟩ := hc
          injection e1 with hqv1; simp only [Prod.mk.injEq] at hqv1; obtain ⟨hq1, hv1⟩ := hqv1
          simp only [frameHalfPCM, C99.Logic.frameOutside, hb] at e2
          have hlt : i < blk.size := by omega
          simp only [↓reduceIte, hlt, Option.some.injEq, Prod.mk.injEq] at e2
          obtain ⟨hq2, hv2⟩ := e2
          refine ⟨by rw [← hq1, ← hq2]; decide, ?_⟩
          rw [← hv1, ← hv2]; simp only [← hrd, List.getElem_map, List.getElem_range]
          congr 1; omega
        · cases e1
      have hs0 : PCMSt m (PointsToRaw b off.toInt.toNat Frac.half raw)
          (frameHalfPCM m (fun _ => False)) :=
        ⟨Heaplet.bytesSlice b off.toInt.toNat Frac.half raw, rfl, hcF,
          (Heaplet.ValidIn.op_iff hcF).mpr ⟨hslice, validIn_frameHalfPCM m _⟩⟩
      exact ⟨blk, rfl, hlo, by omega, hlen, add_blockInfo_frameHalf hb hs0⟩

theorem pcmSt_writeBuf_full {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (hwr : Libc.validWritableRange m b off n = true) :
    ∃ blk raw, m.blocks b = some blk ∧ blk.perm = .rw ∧ 0 ≤ off.toInt ∧ off.toInt + n ≤ blk.size ∧
      raw.length = n ∧ m.readBytes b off n = some raw ∧
      PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b off.toInt.toNat Frac.full raw)
        (frameHalfPCM m (writes [.ptr b off])) := by
  unfold Libc.validWritableRange at hwr
  cases hb : m.blocks b with
  | none => rw [hb] at hwr; cases hwr
  | some blk =>
    rw [hb] at hwr
    simp only [Bool.and_eq_true, beq_iff_eq] at hwr
    obtain ⟨hperm, hin⟩ := hwr
    have hin' := hin
    unfold Mem.inBounds at hin'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hin'
    obtain ⟨hlo, hhi⟩ := hin'
    let raw : List MemByte := (List.range n).map fun k => blk.bytes (off.toInt.toNat + k)
    have hrd : m.readBytes b off n = some raw := by
      unfold Mem.readBytes; rw [hb]
      simp [hin, raw]
    have hlen : raw.length = n := by simp [raw]
    have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    have hslice : Heaplet.ValidIn m (Heaplet.bytesSlice b off.toInt.toNat Frac.full raw) := by
      refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
      intro x i q v e
      simp only [Heaplet.bytesSlice] at e
      split at e
      · next hc =>
        obtain ⟨rfl, h1, h2⟩ := hc
        injection e with hqv; simp only [Prod.mk.injEq] at hqv; obtain ⟨_, hv⟩ := hqv
        refine ⟨blk, hb, by omega, ?_⟩
        rw [← hv]; simp only [raw, List.getElem_map, List.getElem_range]
        congr 1; omega
      · cases e
    have hcF : Heaplet.Compat (Heaplet.bytesSlice b off.toInt.toNat Frac.full raw)
        (frameHalfPCM m (writes [.ptr b off])) := by
      refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
      intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [Heaplet.bytesSlice] at e1
      split at e1
      · next hc =>
        obtain ⟨rfl, _, _⟩ := hc
        simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · cases e1
    have hs0 : PCMSt m (PointsToRaw b off.toInt.toNat Frac.full raw)
        (frameHalfPCM m (writes [.ptr b off])) :=
      ⟨Heaplet.bytesSlice b off.toInt.toNat Frac.full raw, rfl, hcF,
        (Heaplet.ValidIn.op_iff hcF).mpr ⟨hslice, validIn_frameHalfPCM m _⟩⟩
    exact ⟨blk, raw, rfl, hperm, hlo, by omega, hlen, hrd, add_blockInfo_frameHalf hb hs0⟩

theorem wp_member_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {o foff : Nat} {ty fty : CTy} {fld : String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags ty fld = some (foff, fty))
    (hlim : o < ptrDiffLimit)
    (hnext : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) ty) (.memberF .lval fld :: fs)) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hnext
  unfold stepExprPure
  simp only [hfl, bind, Option.bind, int64_ofNat_toInt_lt hlim, ← Int.natCast_add, readPlace, pure]

theorem wp_member_read_pointsTo {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {o foff : Nat} {q : Frac} {sty fty pty : CTy} {fld : String}
    {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hlim : o < ptrDiffLimit)
    (hu : fty.unqual = pty.unqual) (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q pty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .rval fld :: fs)) ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hfl, bind, Option.bind, int64_ofNat_toInt_lt hlim, ← Int.natCast_add,
    readPlace_scalar hsk hmods hrd, pure]

theorem readBuf_of_pointsToRaw {m : Mem} {b : BlockId} {off : Int64} {q : Frac}
    {bs : List UInt8} {R : PProp} {F : Heaplet}
    (hlo : 0 ≤ off.toInt) (hne : 0 < bs.length)
    (hs : PCMSt m (PointsToRaw b off.toInt.toNat q (bs.map MemByte.byte) ∗ R) F) :
    ReadBuf m (.ptr b off) bs.length := by
  obtain ⟨h, hP, hcF, hv⟩ := hs
  obtain ⟨h1, h2, hc12, rfl, h1eq, _⟩ := hP
  subst h1eq
  have hv1 : Heaplet.ValidIn m (Heaplet.bytesSlice b off.toInt.toNat q (bs.map MemByte.byte)) :=
    ((Heaplet.ValidIn.op_iff hcF).mp hv).1 |> fun h12 => ((Heaplet.ValidIn.op_iff hc12).mp h12).1
  cases hlen : bs.length with
  | zero => omega
  | succ k =>
    have h0 := hv1.1 b off.toInt.toNat q (.byte (bs[0]'(by omega))) (by
      simp [Heaplet.bytesSlice, hlen])
    obtain ⟨blk, hb, _, _⟩ := h0
    have hhi : off.toInt.toNat + (k + 1) ≤ blk.size := by
      have hlast := hv1.1 b (off.toInt.toNat + k) q (.byte (bs[k]'(by omega))) (by
        simp [Heaplet.bytesSlice, hlen])
      obtain ⟨blk', hb', hlt, _⟩ := hlast
      rw [hb] at hb'; injection hb' with hb'; subst hb'; omega
    have hin : Mem.inBounds blk off (k + 1) = true := by
      unfold Mem.inBounds; simp only [hlo, hhi, decide_true, Bool.and_self]
    have hrd : m.readBytes b off (k + 1) = some (bs.map MemByte.byte) := by
      unfold Mem.readBytes; rw [hb]
      simp only [hin, guard, pure, Pure.pure, bind, Option.bind, ↓reduceIte, Option.some.injEq]
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.length_map, hlen] at hi2
      simp only [List.getElem_map, List.getElem_range]
      have hi := hv1.1 b (off.toInt.toNat + i) q (.byte (bs[i]'(by omega))) (by
        simp only [Heaplet.bytesSlice, List.length_map, hlen]
        have hc : b = b ∧ off.toInt.toNat ≤ off.toInt.toNat + i ∧ off.toInt.toNat + i < off.toInt.toNat + (k + 1) :=
          ⟨rfl, by omega, by omega⟩
        have hsub : off.toInt.toNat + i - off.toInt.toNat = i := by omega
        simp only [hc, and_self, ↓reduceDIte, hsub, List.getElem_map])
      obtain ⟨blk', hb', _, hbyte⟩ := hi
      rw [hb] at hb'; injection hb' with hb'; subst hb'; exact hbyte
    exact ⟨b, off, bs.map MemByte.byte, bs, rfl, hrd, allConcreteBytes_map_byte bs⟩

end Libidn2.Proof.Common
