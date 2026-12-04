import Rtmpdump.Safety
import C99.Proof.CString
import VCGen.AutoCore
import VCGen.Call
import VCGen.LibcSpecs

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-!
# Shared VCGen Call Specifications and Memory/C-String Helpers for `librtmp/parseurl.c`

Provides:
1. `CallSpec`s for the 7 string/conversion/sscanf external symbols in `Rtmpdump.External.Strings`
   plus the modular external `RTMP_Log` boundary.
2. C-string (`strlenAt`, `memchrStep`, `strncmp`, string literals) and byte-granular
   `DisjointRange` / `AVal` / `TypedCell` framing lemmas used by `ParsePlaypath` and `ParseURL`.
-/
namespace Rtmpdump.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Rtmpdump.Spec Rtmpdump.External.Strings

/-! ## 1. Generic External `CallSpec` Builder -/

/-- Build a terminating `CallSpec` from any external relation `Rel` matching `ext sym`. -/
def CallSpec.of_rel {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (sym : String) (paramTys : List CTy) (retTy : CTy) (variadic : Bool := false)
    (Rel : List Val → Mem → OSState → Val → Mem → OSState → Prop)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hnfn : prog.fns sym = none)
    (hext_ok : ∀ args m os ret m' os',
      ext sym args m os (.ok ret m' os') ↔ Rel args m os ret m' os')
    (hext_ub : ∀ args m os,
      ext sym args m os .ub ↔ ¬ ∃ ret m' os', Rel args m os ret m' os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      pre m_clean os args →
      post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val}
      (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      pre m_clean os args →
      post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hstep_ok : ∀ m os args, pre m os args →
      (∃ ret m' os', Rel args m os ret m' os') ∧
      (∀ ret m' os', Rel args m os ret m' os' → post m os args ret m' os')) :
    CallSpec prog cfg ext where
  sym := sym
  paramTys := paramTys
  retTy := retTy
  variadic := variadic
  pre := pre
  post := post
  pre_mono := hpre_mono
  post_stack := hpost_stack
  post_drop := hpost_drop
  sound := by
    intro s fnTy ptys argVals args fs ctx env blks m os k Q hd hsig hptys hco hpre hcont
    have hco' : Sem.coerceCallArgs m ptys variadic argVals = some args :=
      (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    obtain ⟨⟨ret0, m0', os0', hok0⟩, hpost_of⟩ := hstep_ok m os args hpre
    have hex : ∃ ret m' os', ext sym args m os (.ok ret m' os') :=
      ⟨ret0, m0', os0', (hext_ok args m os ret0 m0' os0').mpr hok0⟩
    have hnoub : ¬ ext sym args m os .ub := fun hub =>
      ((hext_ub args m os).mp hub) ⟨ret0, m0', os0', hok0⟩
    exact WPTerm.of_call_ext hd hnfn hsig hco' hex hnoub fun ret m' os' hext' =>
      hcont ret m' os' (hpost_of ret m' os' ((hext_ok args m os ret m' os').mp hext'))
  sound_safe := by
    intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hptys hco hpre hcont
    have hco' : Sem.coerceCallArgs m ptys variadic argVals = some args :=
      (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    obtain ⟨⟨ret0, m0', os0', hok0⟩, hpost_of⟩ := hstep_ok m os args hpre
    have hnoub : ¬ ext sym args m os .ub := fun hub =>
      ((hext_ub args m os).mp hub) ⟨ret0, m0', os0', hok0⟩
    exact SafeUntil.of_call_ext hd hnfn hsig hco' hnoub fun ret m' os' hext' =>
      hcont ret m' os' (hpost_of ret m' os' ((hext_ok args m os ret m' os').mp hext'))

/-! ## 2. C-String, `memchrStep`, `DisjointRange`, and String-Literal Lemmas -/

theorem ptrDiffLimit_eq : ptrDiffLimit = 2 ^ 63 := rfl

theorem int64_ofInt_add_toInt {off : Int64} {k : Nat}
    (h0 : 0 ≤ off.toInt) (hlt : off.toInt.toNat + k < ptrDiffLimit) :
    (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k := by
  have hlim : ptrDiffLimit = 2 ^ 63 := rfl
  exact int64_ofInt_toInt (by omega) (by omega)

theorem int64_ofInt_add_toNat {off : Int64} {k : Nat}
    (h0 : 0 ≤ off.toInt) (hlt : off.toInt.toNat + k < ptrDiffLimit) :
    (Int64.ofInt (off.toInt + k)).toInt.toNat = off.toInt.toNat + k := by
  rw [int64_ofInt_add_toInt h0 hlt]; omega

theorem memchrStep_of_blocks_eq {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {target : UInt8} {n : Nat} (heq : m2.blocks b = m1.blocks b) :
    Libc.memchrStep m2 b off target n = Libc.memchrStep m1 b off target n := by
  unfold Libc.memchrStep
  simp only [heq]

private theorem strlenAt_go_bytes_exact (blk : Block) (lo : Nat) :
    ∀ fuel i n, blk.size - i = fuel → lo ≤ i → Mem.strlenAt.go blk lo i = some n →
      i ≤ lo + n ∧ lo + n < blk.size ∧ blk.bytes (lo + n) = .byte 0 ∧
        ∀ j, i ≤ j → j < lo + n → ∃ v : UInt8, blk.bytes j = .byte v ∧ v ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i n hleft _ hgo
    have hend : ¬ i < blk.size := by omega
    rw [Mem.strlenAt.go] at hgo
    simp [hend] at hgo
  | succ k ih =>
    intro i n hleft hlo hgo
    have hlive : i < blk.size := by omega
    rw [Mem.strlenAt.go] at hgo
    simp only [hlive, ↓reduceDIte] at hgo
    cases hrd : blk.bytes i with
    | byte v =>
      rw [hrd] at hgo
      by_cases hz : v = 0
      · subst v
        cases hgo
        have heq : lo + (i - lo) = i := by omega
        rw [heq]
        exact ⟨Nat.le_refl _, hlive, hrd, by omega⟩
      · split at hgo
        · exact (hz (MemByte.byte.inj (by assumption))).elim
        · obtain ⟨htail, hbd, hnul, hbef⟩ := ih (i + 1) n (by omega) (by omega) hgo
          refine ⟨by omega, hbd, hnul, fun j hge hlt => ?_⟩
          by_cases heq : j = i
          · exact ⟨v, heq ▸ hrd, hz⟩
          · exact hbef j (by omega) hlt
        · cases hgo
    | undef | ptrFrag _ _ _ | fnFrag _ _ => simp [hrd] at hgo

private theorem strlenAt_go_step_nonnul {blk : Block} {lo i : Nat} {v : UInt8}
    (hlive : i < blk.size) (hv : blk.bytes i = .byte v) (_hnz : v ≠ 0) :
    Mem.strlenAt.go blk lo i = Mem.strlenAt.go blk lo (i + 1) := by
  rw [Mem.strlenAt.go]
  simp only [hlive, ↓reduceDIte, hv]

private theorem strlenAt_go_of_spec (blk : Block) (lo n : Nat)
    (hbd : lo + n < blk.size) (hnul : blk.bytes (lo + n) = .byte 0)
    (hbef : ∀ j, lo ≤ j → j < lo + n → ∃ v : UInt8, blk.bytes j = .byte v ∧ v ≠ 0) :
    ∀ k i, (lo + n) - i = k → lo ≤ i → i ≤ lo + n →
      Mem.strlenAt.go blk lo i = some n := by
  intro k
  induction k with
  | zero =>
    intro i hk hlo hle
    have hi : i = lo + n := by omega
    subst hi
    rw [Mem.strlenAt.go]
    simp only [hbd, ↓reduceDIte, hnul, Option.some.injEq]
    omega
  | succ k' ih =>
    intro i hk hlo hle
    have hlt : i < lo + n := by omega
    have hlive : i < blk.size := by omega
    obtain ⟨v, hv, hnz⟩ := hbef i hlo hlt
    rw [strlenAt_go_step_nonnul hlive hv hnz]
    exact ih (i + 1) (by omega) (by omega) (by omega)

/-- Full characterization of `m.strlenAt b off = some len`. -/
theorem strlenAt_full {m : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hs : m.strlenAt b off = some len) :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat + len < blk.size ∧
      blk.bytes (off.toInt.toNat + len) = .byte 0 ∧
      (∀ j < len, ∃ v : UInt8, blk.bytes (off.toInt.toNat + j) = .byte v ∧ v ≠ 0) := by
  obtain ⟨blk, hb, h0, hlt, _⟩ := strlenAt_spec hs
  unfold Mem.strlenAt at hs
  rw [hb] at hs
  have hcond : (0 ≤ off.toInt && off.toInt.toNat ≤ blk.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h0, by omega⟩
  simp only [bind, Option.bind, guard, Pure.pure, hcond, ↓reduceIte] at hs
  obtain ⟨_, hbd, hnul, hbef⟩ := strlenAt_go_bytes_exact blk off.toInt.toNat _ _ _ rfl (Nat.le_refl _) hs
  refine ⟨blk, hb, h0, hbd, hnul, fun j hj => ?_⟩
  exact hbef (off.toInt.toNat + j) (by omega) (by omega)

/-- Suffix of a valid C string is a valid C string of length `len - k`. -/
theorem strlenAt_suffix {m : Mem} {b : BlockId} {off : Int64} {len k : Nat}
    (hs : m.strlenAt b off = some len) (hk : k ≤ len) :
    m.strlenAt b (Int64.ofInt (off.toInt + k)) = some (len - k) := by
  obtain ⟨blk, hb, h0, hlt, hnul, hbef⟩ := strlenAt_full hs
  have hlim : off.toInt.toNat + k < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hoff_i : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k :=
    int64_ofInt_add_toInt h0 hlim
  have hoff_n : (Int64.ofInt (off.toInt + k)).toInt.toNat = off.toInt.toNat + k :=
    int64_ofInt_add_toNat h0 hlim
  unfold Mem.strlenAt
  rw [hb]
  simp only [bind, Option.bind, guard, Pure.pure, hoff_i]
  have htonat : (off.toInt + (k : Int)).toNat = off.toInt.toNat + k := by omega
  rw [htonat]
  have hcond : (decide (0 ≤ off.toInt + (k : Int)) && decide (off.toInt.toNat + k ≤ blk.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩
  rw [hcond]
  simp only [↓reduceIte]
  have hsum : off.toInt.toNat + k + (len - k) = off.toInt.toNat + len := by omega
  exact strlenAt_go_of_spec blk (off.toInt.toNat + k) (len - k) (by omega)
    (by rw [hsum]; exact hnul)
    (fun j hge hltj => by
      have hidx : j = off.toInt.toNat + (j - off.toInt.toNat) := by omega
      rw [hidx]
      exact hbef (j - off.toInt.toNat) (by omega))
    (len - k) (off.toInt.toNat + k) (by omega) (Nat.le_refl _) (by omega)

/-- Reading byte `k ≤ len` from a valid C string succeeds with an `i8` value;
it is `0` iff `k = len`. -/
theorem strlenAt_readVal_i8 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {len k : Nat} {ty : CTy} (hs : m.strlenAt b off = some len) (hk : k ≤ len)
    (hty : ty.unqual = .int .i8) :
    ∃ (blk : Block) (v : UInt8), m.blocks b = some blk ∧
      blk.bytes (off.toInt.toNat + k) = .byte v ∧
      (v = 0 ↔ k = len) ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + k)) ty = some (.int .i8 v.toBitVec) := by
  obtain ⟨blk, hb, h0, hlt, hnul, hbef⟩ := strlenAt_full hs
  have hlim : off.toInt.toNat + k < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hoff_i : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k :=
    int64_ofInt_add_toInt h0 hlim
  have hoff_n : (Int64.ofInt (off.toInt + k)).toInt.toNat = off.toInt.toNat + k :=
    int64_ofInt_add_toNat h0 hlim
  have hbyte : ∃ v : UInt8, blk.bytes (off.toInt.toNat + k) = .byte v ∧ (v = 0 ↔ k = len) := by
    by_cases heq : k = len
    · subst heq; exact ⟨0, hnul, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · obtain ⟨v, hv, hnz⟩ := hbef k (by omega)
      exact ⟨v, hv, ⟨fun h => False.elim (hnz h), fun h => False.elim (heq h)⟩⟩
  obtain ⟨v, hv, hiff⟩ := hbyte
  have hal1 : Mem.isAligned blk (Int64.ofInt (off.toInt + k)) 1 = true :=
    isAligned_one (by rw [hoff_i]; omega)
  have hin1 : Mem.inBounds blk (Int64.ofInt (off.toInt + k)) 1 = true :=
    inBounds_iff.mpr ⟨by rw [hoff_i]; omega, by rw [hoff_n]; omega⟩
  have hrb : m.readBytes b (Int64.ofInt (off.toInt + k)) 1 = some [.byte v] := by
    rw [readBytes_of_bounds hb hin1, hoff_n]
    change some [blk.bytes (off.toInt.toNat + k + 0)] = some [.byte v]
    rw [Nat.add_zero, hv]
  have hdec : Mem.decodeInt .i8 [.byte v] = some v.toBitVec := by
    have hgd : (([MemByte.byte v].length == IntKind.i8.bytes) = true) := rfl
    simp only [Mem.decodeInt, Mem.decodeInt.go, hgd, guard_true,
      Nat.shiftLeft_zero, Nat.zero_or, bind, Option.bind, pure, Pure.pure]
    apply congrArg some
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, UInt8.toNat_toBitVec, IntKind.bits]
    exact Nat.mod_eq_of_lt v.toBitVec.isLt
  refine ⟨blk, v, hb, hv, hiff, ?_⟩
  unfold Sem.readVal
  rw [← cty_unqual_idem ty, hty]
  have hb1 : IntKind.i8.bits / 8 = 1 := rfl
  simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, hb1, hb, hal1, guard_true, hrb, hdec,
    bind, Option.bind, pure, Pure.pure]

theorem strlenAt_readVal_i8_zero {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {len : Nat} {ty : CTy} (hs : m.strlenAt b off = some len) (hty : ty.unqual = .int .i8) :
    ∃ (blk : Block) (v : UInt8), m.blocks b = some blk ∧
      blk.bytes off.toInt.toNat = .byte v ∧
      (v = 0 ↔ len = 0) ∧
      Sem.readVal tags m b off ty = some (.int .i8 v.toBitVec) := by
  obtain ⟨blk, v, hb, hbyte, hiff, hrd⟩ := strlenAt_readVal_i8 (tags := tags) hs (Nat.zero_le len) hty
  have hoff : Int64.ofInt (off.toInt + (0 : Nat)) = off := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  rw [hoff] at hrd
  rw [Nat.add_zero] at hbyte
  exact ⟨blk, v, hb, hbyte, ⟨fun h => (hiff.mp h).symm, fun h => hiff.mpr h.symm⟩, hrd⟩

/-- `memchrStep` always succeeds over the `len + 1` concrete bytes of a C string. -/
theorem strlenAt_memchrStep_some {m : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hs : m.strlenAt b off = some len) (target : UInt8) :
    ∃ ret, Libc.memchrStep m b off target (len + 1) = some ret := by
  obtain ⟨blk, hb, h0, hlt, hnul, hbef⟩ := strlenAt_full hs
  have hgo : ∀ k i, len + 1 - i = k → i ≤ len + 1 →
      ∃ ret, Libc.memchrStep.go b off target (len + 1) blk off.toInt.toNat i = some ret := by
    intro k
    induction k with
    | zero =>
      intro i hk hle
      have hi : ¬ (i < len + 1) := by omega
      exact ⟨.null, by rw [Libc.memchrStep.go]; simp [hi]⟩
    | succ k' ih =>
      intro i hk hle
      have hi : i < len + 1 := by omega
      have hbyte : ∃ u : UInt8, blk.bytes (off.toInt.toNat + i) = .byte u := by
        by_cases heq : i = len
        · subst heq; exact ⟨0, hnul⟩
        · obtain ⟨u, hu, _⟩ := hbef i (by omega); exact ⟨u, hu⟩
      obtain ⟨u, hu⟩ := hbyte
      rw [Libc.memchrStep.go]
      simp only [hi, ↓reduceDIte, hu]
      by_cases heq : (u == target) = true
      · simp only [heq, ↓reduceIte]; exact ⟨_, rfl⟩
      · have hf : (u == target) = false := Bool.eq_false_iff.mpr heq
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) (by omega) (by omega)
  obtain ⟨ret, hret⟩ := hgo (len + 1) 0 (Nat.sub_zero _) (Nat.zero_le _)
  refine ⟨ret, ?_⟩
  unfold Libc.memchrStep
  have hcond : (0 ≤ off.toInt && off.toInt.toNat + (len + 1) ≤ blk.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h0, by omega⟩
  simp only [hb, hcond, guard_true, bind, Option.bind, hret]

/-- If `strchr` searches for a non-NUL byte `target ≠ 0`, any non-null match has index `i < len`. -/
theorem memchrStep_strchr_nonnul {m : Mem} {b : BlockId} {off : Int64} {len : Nat}
    {target : UInt8} {ret : Val}
    (hs : m.strlenAt b off = some len) (hne0 : target ≠ 0)
    (hr : Libc.memchrStep m b off target (len + 1) = some ret) :
    ret = .null ∨
      ∃ i < len, ret = .ptr b (Int64.ofInt (off.toInt + i)) ∧
        m.strlenAt b (Int64.ofInt (off.toInt + i)) = some (len - i) := by
  obtain ⟨blk, hb, _, _, hnul, _⟩ := strlenAt_full hs
  obtain ⟨blk', hb', _, _, hres⟩ := memchrStep_spec hr
  rw [hb] at hb'; cases hb'
  rcases hres with rfl | ⟨i, hilt, rfl, hbyte⟩
  · exact .inl rfl
  · have hilt' : i < len := by
      by_cases heq : i = len
      · subst heq
        rw [hnul] at hbyte
        exact False.elim (hne0 (MemByte.byte.inj hbyte.symm))
      · omega
    exact .inr ⟨i, hilt', rfl, strlenAt_suffix hs (Nat.le_of_lt hilt')⟩

/-- `strlenAt` is preserved by any `writeBytes` whose range is disjoint from `[off, off + len + 1)`. -/
theorem strlenAt_preserve_writeBytes_disjoint {m m' : Mem} {b bw : BlockId} {off ow : Int64}
    {len : Nat} {bs : List MemByte}
    (hs : m.strlenAt b off = some len)
    (hw : m.writeBytes bw ow bs = some m')
    (hdis : DisjointRange (.ptr bw ow) bs.length (.ptr b off) (len + 1)) :
    m'.strlenAt b off = some len := by
  by_cases hbe : b = bw
  · subst hbe
    obtain ⟨blk, hb, h0, hlt, hnul, hbef⟩ := strlenAt_full hs
    obtain ⟨_, _, _, blk0, blk', hb0, _, hinw, hb', hwa⟩ := writeBytes_spec hw
    rw [hb] at hb0; cases hb0
    have h0w : 0 ≤ ow.toInt := (inBounds_iff.mp hinw).1
    have hdis' := hdis b ow b off rfl rfl
    have hrange : ow.toInt + (bs.length : Int) ≤ off.toInt ∨
        off.toInt + ((len + 1 : Nat) : Int) ≤ ow.toInt := by
      rcases hdis' with hne | h1 | h2
      · exact False.elim (hne rfl)
      · exact .inl h1
      · exact .inr h2
    have hsame : ∀ j, off.toInt.toNat ≤ j → j ≤ off.toInt.toNat + len →
        blk'.bytes j = blk.bytes j := by
      intro j hge hle
      rw [hwa.2 j]
      have hnot : ¬ (ow.toInt.toNat ≤ j ∧ j < ow.toInt.toNat + bs.length) := by
        rcases hrange with h1 | h2
        · intro ⟨_, hlt2⟩; omega
        · intro ⟨hge1, _⟩; omega
      simp only [hnot, ↓reduceIte]
    have hsz : blk'.size = blk.size := hwa.1.1
    unfold Mem.strlenAt
    rw [hb']
    simp only [bind, Option.bind, guard, Pure.pure]
    have hcond : (decide (0 ≤ off.toInt) && decide (off.toInt.toNat ≤ blk'.size)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hsz]; exact ⟨h0, by omega⟩
    rw [hcond]
    simp only [↓reduceIte]
    exact strlenAt_go_of_spec blk' off.toInt.toNat len (by omega)
      (by rw [hsame _ (by omega) (Nat.le_refl _)]; exact hnul)
      (fun j hge hltj => by
        rw [hsame j hge (by omega)]
        have hidx : j = off.toInt.toNat + (j - off.toInt.toNat) := by omega
        rw [hidx]
        exact hbef (j - off.toInt.toNat) (by omega))
      len off.toInt.toNat (by omega) (Nat.le_refl _) (by omega)
  · rwa [strlenAt_of_blocks_eq (writeBytes_blocks_ne hw hbe)]

/-- `DisjointRange` symmetry. -/
theorem disjointRange_symm {p1 p2 : Val} {n1 n2 : Nat}
    (h : DisjointRange p1 n1 p2 n2) : DisjointRange p2 n2 p1 n1 := by
  intro b1 o1 b2 o2 hp1 hp2
  rcases h b2 o2 b1 o1 hp2 hp1 with hne | h1 | h2
  · exact .inl hne.symm
  · exact .inr (.inr h1)
  · exact .inr (.inl h2)

/-- Narrowing the second range preserves `DisjointRange`. -/
theorem disjointRange_sub_right {p1 : Val} {n1 : Nat} {b2 : BlockId} {o2 : Int64}
    {n2 k m_len : Nat}
    (h : DisjointRange p1 n1 (.ptr b2 o2) n2)
    (h0 : 0 ≤ o2.toInt) (hk : k + m_len ≤ n2) (hlim : o2.toInt.toNat + k < ptrDiffLimit) :
    DisjointRange p1 n1 (.ptr b2 (Int64.ofInt (o2.toInt + k))) m_len := by
  intro b1 o1 b2' o2' hp1 hp2
  injection hp2 with hb ho; subst hb ho
  have ho_i : (Int64.ofInt (o2.toInt + k)).toInt = o2.toInt + k := int64_ofInt_add_toInt h0 hlim
  rcases h b1 o1 b2 o2 hp1 rfl with hne | h1 | h2
  · exact .inl hne
  · exact .inr (.inl (by rw [ho_i]; omega))
  · exact .inr (.inr (by rw [ho_i]; omega))

/-- Narrowing the first range preserves `DisjointRange`. -/
theorem disjointRange_sub_left {p2 : Val} {n2 : Nat} {b1 : BlockId} {o1 : Int64}
    {n1 k m_len : Nat}
    (h : DisjointRange (.ptr b1 o1) n1 p2 n2)
    (h0 : 0 ≤ o1.toInt) (hk : k + m_len ≤ n1) (hlim : o1.toInt.toNat + k < ptrDiffLimit) :
    DisjointRange (.ptr b1 (Int64.ofInt (o1.toInt + k))) m_len p2 n2 :=
  disjointRange_symm (disjointRange_sub_right (disjointRange_symm h) h0 hk hlim)

/-- If every byte `0 .. k-1` is a concrete `.byte _` and byte `k` is `.byte 0` inside block `b`,
then `m.strlenAt b 0 ≠ none` and `Readable m (.ptr b 0) (k + 1)`. -/
theorem strlenAt_ne_none_and_readable {m : Mem} {b : BlockId} {blk : Block} {k : Nat}
    (hb : m.blocks b = some blk) (hk : k < blk.size)
    (hbytes : ∀ i < k, ∃ v : UInt8, blk.bytes i = .byte v)
    (hnul : blk.bytes k = .byte 0) :
    m.strlenAt b 0 ≠ none ∧ Readable m (.ptr b 0) (k + 1) := by
  have hgo : ∀ fuel i, k - i = fuel → i ≤ k →
      ∃ n, Mem.strlenAt.go blk 0 i = some n := by
    intro fuel
    induction fuel with
    | zero =>
      intro i hf hle
      have hi : i = k := by omega
      subst i
      exact ⟨k - 0, by rw [Mem.strlenAt.go]; simp [hk, hnul]⟩
    | succ fuel' ih =>
      intro i hf hle
      have hilt : i < k := by omega
      have hlive : i < blk.size := by omega
      obtain ⟨v, hv⟩ := hbytes i hilt
      by_cases hv0 : v = 0
      · subst hv0
        exact ⟨i - 0, by rw [Mem.strlenAt.go]; simp [hlive, hv]⟩
      · rw [strlenAt_go_step_nonnul hlive hv hv0]
        exact ih (i + 1) (by omega) (by omega)
  obtain ⟨n, hn⟩ := hgo k 0 (Nat.sub_zero _) (Nat.zero_le _)
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hstr : m.strlenAt b 0 = some n := by
    unfold Mem.strlenAt
    rw [hb]
    simp only [bind, Option.bind, guard, Pure.pure, h0]
    have hcond : (decide (0 ≤ (0 : Int)) && decide ((0 : Int).toNat ≤ blk.size)) = true := by
      simp
    rw [hcond]
    simp only [↓reduceIte, Int.toNat_zero]
    exact hn
  refine ⟨by rw [hstr]; simp, b, 0, blk, rfl, hb, inBounds_iff.mpr ⟨by simp [h0], by simp [h0]; omega⟩, ?_⟩
  intro i hi
  simp only [h0, Int.toNat_zero, Nat.zero_add]
  by_cases heq : i = k
  · subst heq; exact ⟨0, hnul⟩
  · exact hbytes i (by omega)

/-- If `strncmp(s1, s2, n) == 0` where `n ≤ strlen(s2)`, then `n ≤ strlen(s1)`. -/
theorem strncmp_zero_len_ge {m : Mem} {b1 b2 : BlockId} {o1 o2 : Int64} {len1 len2 n : Nat}
    (h1 : m.strlenAt b1 o1 = some len1) (h2 : m.strlenAt b2 o2 = some len2)
    (hn : n ≤ len2)
    (heq : ∀ j < min n (min (len1 + 1) (len2 + 1)),
      m.readBytes b1 (Int64.ofInt (o1.toInt + j)) 1 =
      m.readBytes b2 (Int64.ofInt (o2.toInt + j)) 1) :
    n ≤ len1 := by
  refine Nat.le_of_not_lt fun hlt1 => ?_
  have hj : len1 < min n (min (len1 + 1) (len2 + 1)) := by omega
  have heq_j := heq len1 hj
  obtain ⟨blk1, hb1, h01, hlt1b, hnul1, _⟩ := strlenAt_full h1
  obtain ⟨blk2, hb2, h02, hlt2b, _, hbef2⟩ := strlenAt_full h2
  obtain ⟨v2, hv2, hnz2⟩ := hbef2 len1 (by omega)
  have hlim1 : o1.toInt.toNat + len1 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk1.sizeLt
  have hlim2 : o2.toInt.toNat + len1 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk2.sizeLt
  have hr1 : m.readBytes b1 (Int64.ofInt (o1.toInt + len1)) 1 = some [.byte 0] := by
    rw [readBytes_of_bounds hb1 (inBounds_iff.mpr
        ⟨by rw [int64_ofInt_add_toInt h01 hlim1]; omega,
         by rw [int64_ofInt_add_toNat h01 hlim1]; omega⟩),
      int64_ofInt_add_toNat h01 hlim1]
    change some [blk1.bytes (o1.toInt.toNat + len1 + 0)] = some [.byte 0]
    rw [Nat.add_zero, hnul1]
  have hr2 : m.readBytes b2 (Int64.ofInt (o2.toInt + len1)) 1 = some [.byte v2] := by
    rw [readBytes_of_bounds hb2 (inBounds_iff.mpr
        ⟨by rw [int64_ofInt_add_toInt h02 hlim2]; omega,
         by rw [int64_ofInt_add_toNat h02 hlim2]; omega⟩),
      int64_ofInt_add_toNat h02 hlim2]
    change some [blk2.bytes (o2.toInt.toNat + len1 + 0)] = some [.byte v2]
    rw [Nat.add_zero, hv2]
  rw [hr1, hr2] at heq_j
  cases heq_j
  exact hnz2 rfl

/-- String literal allocation via `allocAt` yields a valid C string with exact bytes. -/
theorem allocAt_strLit_props {m : Mem} {bid : BlockId} {hle : m.nextBlock ≤ bid} {base : UInt64}
    {str : String} (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnonnul : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0) :
    let m' := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    m'.strlenAt bid 0 = some str.utf8ByteSize ∧
    m'.readBytes bid 0 (str.utf8ByteSize + 1) =
      some ((str.toUTF8.data.toList ++ [0]).map MemByte.byte) ∧
    (Libc.hasPctN str.toUTF8.data.toList = false → Libc.printfFmtOk m' bid 0) := by
  intro m'
  let blk : Block := ⟨str.utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte ((str.toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hb : m'.blocks bid = some blk := allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _
  have hlen_utf : str.toUTF8.size = str.utf8ByteSize := rfl
  have hlen_list : str.toUTF8.data.toList.length = str.utf8ByteSize := by
    change str.toUTF8.data.size = str.utf8ByteSize
    exact hlen_utf
  have hnul_idx : (str.toUTF8[str.utf8ByteSize]?).getD 0 = 0 := by
    have hnone : str.toUTF8[str.utf8ByteSize]? = none := by
      change str.toUTF8.data[str.utf8ByteSize]? = none
      exact Array.getElem?_eq_none (by rw [← hlen_utf]; exact Nat.le_refl _)
    rw [hnone]; rfl
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hstr : m'.strlenAt bid 0 = some str.utf8ByteSize := by
    unfold Mem.strlenAt
    rw [hb]
    simp only [bind, Option.bind, guard, Pure.pure, h0]
    have hcond : (decide (0 ≤ (0 : Int)) && decide ((0 : Int).toNat ≤ blk.size)) = true := by
      simp [blk]
    rw [hcond]
    simp only [↓reduceIte, Int.toNat_zero]
    exact strlenAt_go_of_spec blk 0 str.utf8ByteSize (by simp [blk])
      (by simp [blk])
      (fun j _ hj => ⟨(str.toUTF8[j]?).getD 0, rfl, hnonnul j (by omega)⟩)
      str.utf8ByteSize 0 (by omega) (Nat.le_refl _) (by omega)
  have hget : ∀ (i : Nat) (hi : i < str.utf8ByteSize),
      (str.toUTF8[i]?).getD 0 = str.toUTF8.data.toList[i]'(by rw [hlen_list]; exact hi) := by
    intro i hi
    have hlt : i < str.toUTF8.data.size := by rw [← hlen_utf] at hi; exact hi
    change (str.toUTF8.data[i]?).getD 0 = str.toUTF8.data.toList[i]'(by rw [hlen_list]; exact hi)
    rw [Array.getElem?_eq_getElem hlt]
    rfl
  have hrb : m'.readBytes bid 0 (str.utf8ByteSize + 1) =
      some ((str.toUTF8.data.toList ++ [0]).map MemByte.byte) := by
    have hin : Mem.inBounds blk 0 (str.utf8ByteSize + 1) = true :=
      inBounds_iff.mpr ⟨by simp [h0], by simp [h0, blk]⟩
    rw [readBytes_of_bounds hb hin]
    apply congrArg some
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, h0, Int.toNat_zero, Nat.zero_add]
      by_cases hlt : i < str.utf8ByteSize
      · have hlt2 : i < str.toUTF8.data.toList.length := by rw [hlen_list]; exact hlt
        rw [List.getElem_append_left hlt2]
        exact congrArg MemByte.byte (hget i hlt)
      · have heq : i = str.utf8ByteSize := by simp at hi1; omega
        subst heq
        rw [List.getElem_append_right (by rw [hlen_list]; exact Nat.le_refl _)]
        simp [blk]
  refine ⟨hstr, hrb, fun hpn => ?_⟩
  have hin0 : Mem.inBounds blk 0 str.utf8ByteSize = true :=
    inBounds_iff.mpr ⟨by simp [h0], by simp [h0, blk]⟩
  have hrb0 : m'.readBytes bid 0 str.utf8ByteSize = some (str.toUTF8.data.toList.map MemByte.byte) := by
    rw [readBytes_of_bounds hb hin0]
    apply congrArg some
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, h0, Int.toNat_zero, Nat.zero_add]
      exact congrArg MemByte.byte (hget i (by simpa using hi1))
  have hall : ∀ xs : List UInt8, Libc.allConcreteBytes (xs.map MemByte.byte) = some xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [Libc.allConcreteBytes, ih]
  exact ⟨str.utf8ByteSize, str.toUTF8.data.toList.map MemByte.byte, str.toUTF8.data.toList,
    hstr, hrb0, hall _, hpn⟩

/-! ## 3. `ExtStringsOk` & `LogCallOk` Inversion Lemmas + `CallSpec`s -/

private theorem extStringsOk_strchr_inv {b : BlockId} {off : Int64} {c : BitVec 32}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtStringsOk "strchr" [.ptr b off, .int .i32 c] m os ret m' os') :
    m' = m ∧ os' = os ∧ ∃ len, m.strlenAt b off = some len ∧
      Libc.memchrStep m b off (UInt8.ofNat (c.toNat % 256)) (len + 1) = some ret := by
  have aux : ∀ {fn args mA osA retA mB osB}, ExtStringsOk fn args mA osA retA mB osB →
      fn = "strchr" → args = [.ptr b off, .int .i32 c] →
      mB = mA ∧ osB = osA ∧ ∃ len, mA.strlenAt b off = some len ∧
        Libc.memchrStep mA b off (UInt8.ofNat (c.toNat % 256)) (len + 1) = some retA := by
    intro fn args mA osA retA mB osB hx
    cases hx with
    | strchr_ok b' off' c' len ret' m0 os0 hs hr =>
      intro _ hargs
      injection hargs with h0 h1; injection h0 with hb ho; injection h1 with h2
      injection h2 with _ hc; subst hb ho hc
      exact ⟨rfl, rfl, len, hs, hr⟩
    | _ => intro hfn _; exact absurd hfn (by decide)
  exact aux h rfl rfl

private theorem extStringsOk_strstr_inv {bh bn : BlockId} {oh on_ : Int64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtStringsOk "strstr" [.ptr bh oh, .ptr bn on_] m os ret m' os') :
    m' = m ∧ os' = os ∧ ∃ hlen nlen, m.strlenAt bh oh = some hlen ∧ m.strlenAt bn on_ = some nlen ∧
      (ret = .null ∨ ∃ i, i + nlen ≤ hlen ∧ ret = .ptr bh (Int64.ofInt (oh.toInt + i))) := by
  have aux : ∀ {fn args mA osA retA mB osB}, ExtStringsOk fn args mA osA retA mB osB →
      fn = "strstr" → args = [.ptr bh oh, .ptr bn on_] →
      mB = mA ∧ osB = osA ∧ ∃ hlen nlen, mA.strlenAt bh oh = some hlen ∧ mA.strlenAt bn on_ = some nlen ∧
        (retA = .null ∨ ∃ i, i + nlen ≤ hlen ∧ retA = .ptr bh (Int64.ofInt (oh.toInt + i))) := by
    intro fn args mA osA retA mB osB hx
    cases hx with
    | strstr_null bh' bn' oh' on' hlen nlen m0 os0 hh hn =>
      intro _ hargs
      injection hargs with h0 h1; injection h0 with hbh hoh; injection h1 with h2
      injection h2 with hbn hon; subst hbh hoh hbn hon
      exact ⟨rfl, rfl, hlen, nlen, hh, hn, .inl rfl⟩
    | strstr_hit bh' bn' oh' on' hlen nlen i m0 os0 hh hn hhi _ =>
      intro _ hargs
      injection hargs with h0 h1; injection h0 with hbh hoh; injection h1 with h2
      injection h2 with hbn hon; subst hbh hoh hbn hon
      exact ⟨rfl, rfl, hlen, nlen, hh, hn, .inr ⟨i, hhi, rfl⟩⟩
    | _ => intro hfn _; exact absurd hfn (by decide)
  exact aux h rfl rfl

private theorem extStringsOk_strncmp_inv {b1 b2 : BlockId} {o1 o2 : Int64} {n : BitVec 64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtStringsOk "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os ret m' os') :
    m' = m ∧ os' = os ∧ ∃ (len1 len2 : Nat) (r : BitVec 32),
      m.strlenAt b1 o1 = some len1 ∧ m.strlenAt b2 o2 = some len2 ∧ ret = .int .i32 r ∧
      (r = 0 → ∀ j < min n.toNat (min (len1 + 1) (len2 + 1)),
        m.readBytes b1 (Int64.ofInt (o1.toInt + j)) 1 =
        m.readBytes b2 (Int64.ofInt (o2.toInt + j)) 1) := by
  have aux : ∀ {fn args mA osA retA mB osB}, ExtStringsOk fn args mA osA retA mB osB →
      fn = "strncmp" → args = [.ptr b1 o1, .ptr b2 o2, .int .u64 n] →
      mB = mA ∧ osB = osA ∧ ∃ (len1 len2 : Nat) (r : BitVec 32),
        mA.strlenAt b1 o1 = some len1 ∧ mA.strlenAt b2 o2 = some len2 ∧ retA = .int .i32 r ∧
        (r = 0 → ∀ j < min n.toNat (min (len1 + 1) (len2 + 1)),
          mA.readBytes b1 (Int64.ofInt (o1.toInt + j)) 1 =
          mA.readBytes b2 (Int64.ofInt (o2.toInt + j)) 1) := by
    intro fn args mA osA retA mB osB hx
    cases hx with
    | strncmp_ok b1' b2' o1' o2' n' len1 len2 r m0 os0 h1 h2 heq =>
      intro _ hargs
      injection hargs with h0 ht; injection h0 with hb1 ho1
      injection ht with h1' ht2; injection h1' with hb2 ho2
      injection ht2 with h2'; injection h2' with _ hn; subst hb1 ho1 hb2 ho2 hn
      exact ⟨rfl, rfl, len1, len2, r, h1, h2, rfl, heq⟩
    | _ => intro hfn _; exact absurd hfn (by decide)
  exact aux h rfl rfl

private theorem extStringsOk_strncasecmp_inv {b1 b2 : BlockId} {o1 o2 : Int64} {n : BitVec 64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtStringsOk "strncasecmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os ret m' os') :
    m' = m ∧ os' = os ∧ ∃ (r : BitVec 32), ret = .int .i32 r := by
  have aux : ∀ {fn args mA osA retA mB osB}, ExtStringsOk fn args mA osA retA mB osB →
      fn = "strncasecmp" → mB = mA ∧ osB = osA ∧ ∃ (r : BitVec 32), retA = .int .i32 r := by
    intro fn args mA osA retA mB osB hx
    cases hx with
    | strncasecmp_ok _ _ _ _ _ _ _ r _ _ _ _ => intro _; exact ⟨rfl, rfl, r, rfl⟩
    | _ => intro hfn; exact absurd hfn (by decide)
  exact aux h rfl

private theorem extStringsOk_strcpy_inv {bd bs : BlockId} {od os_ : Int64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtStringsOk "strcpy" [.ptr bd od, .ptr bs os_] m os ret m' os') :
    ret = .ptr bd od ∧ os' = os ∧ ∃ len raw,
      m.strlenAt bs os_ = some len ∧ m.readBytes bs os_ (len + 1) = some raw ∧
      m.writeBytes bd od raw = some m' := by
  have aux : ∀ {fn args mA osA retA mB osB}, ExtStringsOk fn args mA osA retA mB osB →
      fn = "strcpy" → args = [.ptr bd od, .ptr bs os_] →
      retA = .ptr bd od ∧ osB = osA ∧ ∃ len raw,
        mA.strlenAt bs os_ = some len ∧ mA.readBytes bs os_ (len + 1) = some raw ∧
        mA.writeBytes bd od raw = some mB := by
    intro fn args mA osA retA mB osB hx
    cases hx with
    | strcpy_ok bd' bs' od' os' len raw m0 m1 os0 hs hr _ hw =>
      intro _ hargs
      injection hargs with h0 h1; injection h0 with hbd hod; injection h1 with h2
      injection h2 with hbs hos; subst hbd hod hbs hos
      exact ⟨rfl, rfl, len, raw, hs, hr, hw⟩
    | _ => intro hfn _; exact absurd hfn (by decide)
  exact aux h rfl rfl

private theorem extStringsOk_atoi_inv {b : BlockId} {off : Int64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtStringsOk "atoi" [.ptr b off] m os ret m' os') :
    os' = os ∧ (∃ r : BitVec 32, ret = .int .i32 r) ∧
      (m' = m ∨ Libc.writeErrno m os 34 = some m') := by
  have aux : ∀ {fn args mA osA retA mB osB}, ExtStringsOk fn args mA osA retA mB osB →
      fn = "atoi" → osB = osA ∧ (∃ r : BitVec 32, retA = .int .i32 r) ∧
        (mB = mA ∨ Libc.writeErrno mA osA 34 = some mB) := by
    intro fn args mA osA retA mB osB hx
    cases hx with
    | atoi_ok _ _ _ r _ _ _ _ hm => intro _; exact ⟨rfl, ⟨r, rfl⟩, hm⟩
    | _ => intro hfn; exact absurd hfn (by decide)
  exact aux h rfl

private theorem extStringsOk_sscanf_inv {bs bf bc : BlockId} {os_ of_ oc : Int64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtStringsOk "sscanf" [.ptr bs os_, .ptr bf of_, .ptr bc oc] m os ret m' os') :
    os' = os ∧
      ((∃ r : BitVec 32, ret = .int .i32 r ∧ r.toInt ≠ 1 ∧ m' = m) ∨
       (ret = .int .i32 1 ∧ ∃ v : BitVec 32, Sem.writeVal m bc oc (.int .u32) (.int .u32 v) = some m')) := by
  have aux : ∀ {fn args mA osA retA mB osB}, ExtStringsOk fn args mA osA retA mB osB →
      fn = "sscanf" → args = [.ptr bs os_, .ptr bf of_, .ptr bc oc] →
      osB = osA ∧
        ((∃ r : BitVec 32, retA = .int .i32 r ∧ r.toInt ≠ 1 ∧ mB = mA) ∨
         (retA = .int .i32 1 ∧ ∃ v : BitVec 32, Sem.writeVal mA bc oc (.int .u32) (.int .u32 v) = some mB)) := by
    intro fn args mA osA retA mB osB hx
    cases hx with
    | sscanf_hex_fail _ _ _ _ _ _ _ r _ _ _ _ _ hne =>
      intro _ _; exact ⟨rfl, .inl ⟨r, rfl, hne, rfl⟩⟩
    | sscanf_hex_ok bs' bf' bc' os' of' oc' _ v _ _ _ _ _ hw =>
      intro _ hargs
      injection hargs with _ h1; injection h1 with _ h2; injection h2 with h3
      injection h3 with hbc hoc; subst hbc hoc
      exact ⟨rfl, .inr ⟨rfl, v, hw⟩⟩
    | _ => intro hfn _; exact absurd hfn (by decide)
  exact aux h rfl rfl

/-! ### 3.1 `strchr` -/

def StrchrPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (b : BlockId) (off : Int64) (c : BitVec 32) (len : Nat),
    args = [.ptr b off, .int .i32 c] ∧ m.strlenAt b off = some len

def StrchrPost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemUnchanged m m' ∧ os' = os ∧
  ∃ (b : BlockId) (off : Int64) (c : BitVec 32) (len : Nat),
    args = [.ptr b off, .int .i32 c] ∧ m.strlenAt b off = some len ∧
    Libc.memchrStep m b off (UInt8.ofNat (c.toNat % 256)) (len + 1) = some rv

def strchrSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "strchr" = none)
    (hext : ∀ args m os out, ext "strchr" args m os out ↔ ExtStringsStep "strchr" args m os out) :
    CallSpec prog cfg ext :=
  CallSpec.of_rel "strchr" [.ptr (.const_ (.int .i8)), .int .i32] (.ptr (.int .i8)) false
    (ExtStringsOk "strchr") StrchrPre StrchrPost hnfn
    (fun args m os ret m' os' => hext args m os (.ok ret m' os'))
    (fun args m os => hext args m os .ub)
    (fun {_ m _ _} bs _ habs hagree _ _ hpre => by
      rcases hpre with ⟨b, off, c, len, rfl, hs⟩
      obtain ⟨_, hb, _, _, _⟩ := strlenAt_spec hs
      have hnot : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
      exact ⟨b, off, c, len, rfl, by rwa [strlenAt_of_blocks_eq (hagree b hnot)]⟩)
    (fun _ _ _ _ _ _ _ ⟨hmem, _⟩ =>
      ⟨hmem.post_stack.1, fun b _ blk hbm hk => hmem.post_stack.2 b blk hbm hk,
       fun b blk hbm hk => ⟨blk, hmem.post_stack.2 b blk hbm hk, hk⟩⟩)
    (fun {m_clean m m_after os os' args rv} bs hnb habs hagree _ _
        ⟨b0, off0, c0, len0, hargs0, hs0⟩ ⟨hmem, hos, b, off, c, len, hargs, hs, hr⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with h0 h1; injection h0 with hb ho; injection h1 with h2
      injection h2 with _ hc; subst b0 off0 c0
      obtain ⟨_, hb, _, _, _⟩ := strlenAt_spec hs0
      have hnot : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
      have hs' : m_clean.strlenAt b off = some len := by
        rwa [← strlenAt_of_blocks_eq (hagree b hnot)]
      have hr' : Libc.memchrStep m_clean b off (UInt8.ofNat (c.toNat % 256)) (len + 1) = some rv := by
        rwa [← memchrStep_of_blocks_eq (hagree b hnot)]
      exact ⟨MemUnchanged.post_drop hnb habs hagree hmem, hos, b, off, c, len, hargs, hs', hr'⟩)
    (fun m os args hpre => by
      rcases hpre with ⟨b, off, c, len, rfl, hs⟩
      obtain ⟨ret0, hret0⟩ := strlenAt_memchrStep_some hs (UInt8.ofNat (c.toNat % 256))
      refine ⟨⟨ret0, m, os, .strchr_ok b off c len ret0 m os hs hret0⟩, fun ret m' os' hok => ?_⟩
      obtain ⟨rfl, rfl, len', hs', hr'⟩ := extStringsOk_strchr_inv hok
      rw [hs] at hs'; cases hs'
      exact ⟨MemUnchanged.refl _, rfl, b, off, c, len, rfl, hs, hr'⟩)

/-! ### 3.2 `strstr` -/

def StrstrPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (bh bn : BlockId) (oh on_ : Int64) (hlen nlen : Nat),
    args = [.ptr bh oh, .ptr bn on_] ∧ m.strlenAt bh oh = some hlen ∧ m.strlenAt bn on_ = some nlen

def StrstrPost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemUnchanged m m' ∧ os' = os ∧
  ∃ (bh bn : BlockId) (oh on_ : Int64) (hlen nlen : Nat),
    args = [.ptr bh oh, .ptr bn on_] ∧ m.strlenAt bh oh = some hlen ∧ m.strlenAt bn on_ = some nlen ∧
    (rv = .null ∨ ∃ i, i + nlen ≤ hlen ∧ rv = .ptr bh (Int64.ofInt (oh.toInt + i)))

def strstrSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "strstr" = none)
    (hext : ∀ args m os out, ext "strstr" args m os out ↔ ExtStringsStep "strstr" args m os out) :
    CallSpec prog cfg ext :=
  CallSpec.of_rel "strstr" [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))] (.ptr (.int .i8)) false
    (ExtStringsOk "strstr") StrstrPre StrstrPost hnfn
    (fun args m os ret m' os' => hext args m os (.ok ret m' os'))
    (fun args m os => hext args m os .ub)
    (fun {_ m _ _} bs _ habs hagree _ _ hpre => by
      rcases hpre with ⟨bh, bn, oh, on_, hlen, nlen, rfl, hh, hn⟩
      obtain ⟨_, hbh, _, _, _⟩ := strlenAt_spec hh
      obtain ⟨_, hbn, _, _, _⟩ := strlenAt_spec hn
      have hnh : bh ∉ bs := fun hm => by rw [habs bh hm] at hbh; cases hbh
      have hnn : bn ∉ bs := fun hm => by rw [habs bn hm] at hbn; cases hbn
      exact ⟨bh, bn, oh, on_, hlen, nlen, rfl,
        by rwa [strlenAt_of_blocks_eq (hagree bh hnh)],
        by rwa [strlenAt_of_blocks_eq (hagree bn hnn)]⟩)
    (fun _ _ _ _ _ _ _ ⟨hmem, _⟩ =>
      ⟨hmem.post_stack.1, fun b _ blk hbm hk => hmem.post_stack.2 b blk hbm hk,
       fun b blk hbm hk => ⟨blk, hmem.post_stack.2 b blk hbm hk, hk⟩⟩)
    (fun {m_clean m m_after os os' args rv} bs hnb habs hagree _ _
        ⟨bh0, bn0, oh0, on0, _, _, hargs0, hh0, hn0⟩
        ⟨hmem, hos, bh, bn, oh, on_, hlen, nlen, hargs, hh, hn, hres⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with h0 h1; injection h0 with hbh hoh; injection h1 with h2
      injection h2 with hbn hon; subst bh0 bn0 oh0 on0
      obtain ⟨_, hbh, _, _, _⟩ := strlenAt_spec hh0
      obtain ⟨_, hbn, _, _, _⟩ := strlenAt_spec hn0
      have hnh : bh ∉ bs := fun hm => by rw [habs bh hm] at hbh; cases hbh
      have hnn : bn ∉ bs := fun hm => by rw [habs bn hm] at hbn; cases hbn
      exact ⟨MemUnchanged.post_drop hnb habs hagree hmem, hos, bh, bn, oh, on_, hlen, nlen, hargs,
        by rwa [← strlenAt_of_blocks_eq (hagree bh hnh)],
        by rwa [← strlenAt_of_blocks_eq (hagree bn hnn)], hres⟩)
    (fun m os args hpre => by
      rcases hpre with ⟨bh, bn, oh, on_, hlen, nlen, rfl, hh, hn⟩
      refine ⟨⟨.null, m, os, .strstr_null bh bn oh on_ hlen nlen m os hh hn⟩, fun ret m' os' hok => ?_⟩
      obtain ⟨rfl, rfl, hlen', nlen', hh', hn', hres⟩ := extStringsOk_strstr_inv hok
      rw [hh] at hh'; cases hh'; rw [hn] at hn'; cases hn'
      exact ⟨MemUnchanged.refl _, rfl, bh, bn, oh, on_, hlen, nlen, rfl, hh, hn, hres⟩)

/-! ### 3.3 `strncmp` -/

def StrncmpPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (b1 b2 : BlockId) (o1 o2 : Int64) (n : BitVec 64) (len1 len2 : Nat),
    args = [.ptr b1 o1, .ptr b2 o2, .int .u64 n] ∧ m.strlenAt b1 o1 = some len1 ∧ m.strlenAt b2 o2 = some len2

def StrncmpPost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemUnchanged m m' ∧ os' = os ∧
  ∃ (b1 b2 : BlockId) (o1 o2 : Int64) (n : BitVec 64) (len1 len2 : Nat) (r : BitVec 32),
    args = [.ptr b1 o1, .ptr b2 o2, .int .u64 n] ∧ m.strlenAt b1 o1 = some len1 ∧
    m.strlenAt b2 o2 = some len2 ∧ rv = .int .i32 r ∧
    (r = 0 → n.toNat ≤ len2 → n.toNat ≤ len1)

def strncmpSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "strncmp" = none)
    (hext : ∀ args m os out, ext "strncmp" args m os out ↔ ExtStringsStep "strncmp" args m os out) :
    CallSpec prog cfg ext :=
  CallSpec.of_rel "strncmp" [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8)), .int .u64]
    (.int .i32) false (ExtStringsOk "strncmp") StrncmpPre StrncmpPost hnfn
    (fun args m os ret m' os' => hext args m os (.ok ret m' os'))
    (fun args m os => hext args m os .ub)
    (fun {_ m _ _} bs _ habs hagree _ _ hpre => by
      rcases hpre with ⟨b1, b2, o1, o2, n, l1, l2, rfl, h1, h2⟩
      obtain ⟨_, hb1, _, _, _⟩ := strlenAt_spec h1
      obtain ⟨_, hb2, _, _, _⟩ := strlenAt_spec h2
      have hn1 : b1 ∉ bs := fun hm => by rw [habs b1 hm] at hb1; cases hb1
      have hn2 : b2 ∉ bs := fun hm => by rw [habs b2 hm] at hb2; cases hb2
      exact ⟨b1, b2, o1, o2, n, l1, l2, rfl,
        by rwa [strlenAt_of_blocks_eq (hagree b1 hn1)],
        by rwa [strlenAt_of_blocks_eq (hagree b2 hn2)]⟩)
    (fun _ _ _ _ _ _ _ ⟨hmem, _⟩ =>
      ⟨hmem.post_stack.1, fun b _ blk hbm hk => hmem.post_stack.2 b blk hbm hk,
       fun b blk hbm hk => ⟨blk, hmem.post_stack.2 b blk hbm hk, hk⟩⟩)
    (fun {m_clean m m_after os os' args rv} bs hnb habs hagree _ _
        ⟨b10, b20, o10, o20, n0, _, _, hargs0, h10, h20⟩
        ⟨hmem, hos, b1, b2, o1, o2, n, l1, l2, r, hargs, h1, h2, hrv, hge⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with ha ht; injection ha with hb1 ho1
      injection ht with hb ht2; injection hb with hb2 ho2
      injection ht2 with hc; injection hc with _ hn; subst b10 b20 o10 o20 n0
      obtain ⟨_, hb1, _, _, _⟩ := strlenAt_spec h10
      obtain ⟨_, hb2, _, _, _⟩ := strlenAt_spec h20
      have hn1 : b1 ∉ bs := fun hm => by rw [habs b1 hm] at hb1; cases hb1
      have hn2 : b2 ∉ bs := fun hm => by rw [habs b2 hm] at hb2; cases hb2
      exact ⟨MemUnchanged.post_drop hnb habs hagree hmem, hos, b1, b2, o1, o2, n, l1, l2, r, hargs,
        by rwa [← strlenAt_of_blocks_eq (hagree b1 hn1)],
        by rwa [← strlenAt_of_blocks_eq (hagree b2 hn2)], hrv, hge⟩)
    (fun m os args hpre => by
      rcases hpre with ⟨b1, b2, o1, o2, n, l1, l2, rfl, h1, h2⟩
      refine ⟨⟨.int .i32 1, m, os, .strncmp_ok b1 b2 o1 o2 n l1 l2 1 m os h1 h2
        (fun h => by cases h)⟩, fun ret m' os' hok => ?_⟩
      obtain ⟨rfl, rfl, l1', l2', r, h1', h2', rfl, heq⟩ := extStringsOk_strncmp_inv hok
      rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
      exact ⟨MemUnchanged.refl _, rfl, b1, b2, o1, o2, n, l1, l2, r, rfl, h1, h2, rfl,
        fun hr0 hn => strncmp_zero_len_ge h1 h2 hn (heq hr0)⟩)

/-! ### 3.4 `strncasecmp` -/

def StrncasecmpPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (b1 b2 : BlockId) (o1 o2 : Int64) (n : BitVec 64) (len1 len2 : Nat),
    args = [.ptr b1 o1, .ptr b2 o2, .int .u64 n] ∧ m.strlenAt b1 o1 = some len1 ∧ m.strlenAt b2 o2 = some len2

def StrncasecmpPost (m : Mem) (os : OSState) (_ : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemUnchanged m m' ∧ os' = os ∧ ∃ r : BitVec 32, rv = .int .i32 r

def strncasecmpSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "strncasecmp" = none)
    (hext : ∀ args m os out, ext "strncasecmp" args m os out ↔ ExtStringsStep "strncasecmp" args m os out) :
    CallSpec prog cfg ext :=
  CallSpec.of_rel "strncasecmp" [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8)), .int .u64]
    (.int .i32) false (ExtStringsOk "strncasecmp") StrncasecmpPre StrncasecmpPost hnfn
    (fun args m os ret m' os' => hext args m os (.ok ret m' os'))
    (fun args m os => hext args m os .ub)
    (fun {_ m _ _} bs _ habs hagree _ _ hpre => by
      rcases hpre with ⟨b1, b2, o1, o2, n, l1, l2, rfl, h1, h2⟩
      obtain ⟨_, hb1, _, _, _⟩ := strlenAt_spec h1
      obtain ⟨_, hb2, _, _, _⟩ := strlenAt_spec h2
      have hn1 : b1 ∉ bs := fun hm => by rw [habs b1 hm] at hb1; cases hb1
      have hn2 : b2 ∉ bs := fun hm => by rw [habs b2 hm] at hb2; cases hb2
      exact ⟨b1, b2, o1, o2, n, l1, l2, rfl,
        by rwa [strlenAt_of_blocks_eq (hagree b1 hn1)],
        by rwa [strlenAt_of_blocks_eq (hagree b2 hn2)]⟩)
    (fun _ _ _ _ _ _ _ ⟨hmem, _⟩ =>
      ⟨hmem.post_stack.1, fun b _ blk hbm hk => hmem.post_stack.2 b blk hbm hk,
       fun b blk hbm hk => ⟨blk, hmem.post_stack.2 b blk hbm hk, hk⟩⟩)
    (fun {_ _ _ _ _ _ _} bs hnb habs hagree _ _ _ ⟨hmem, hos, hr⟩ =>
      ⟨MemUnchanged.post_drop hnb habs hagree hmem, hos, hr⟩)
    (fun m os args hpre => by
      rcases hpre with ⟨b1, b2, o1, o2, n, l1, l2, rfl, h1, h2⟩
      refine ⟨⟨.int .i32 0, m, os, .strncasecmp_ok b1 b2 o1 o2 n l1 l2 0 m os h1 h2⟩,
        fun ret m' os' hok => ?_⟩
      obtain ⟨rfl, rfl, r, rfl⟩ := extStringsOk_strncasecmp_inv hok
      exact ⟨MemUnchanged.refl _, rfl, r, rfl⟩)

/-! ### 3.5 `strcpy` -/

def StrcpyPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (bd bs : BlockId) (od os_ : Int64) (len : Nat) (raw : List MemByte) (blkD : Block),
    args = [.ptr bd od, .ptr bs os_] ∧
    m.strlenAt bs os_ = some len ∧
    m.readBytes bs os_ (len + 1) = some raw ∧
    Libc.ptrDisjointOrEq bd od bs os_ (len + 1) = true ∧
    m.blocks bd = some blkD ∧ blkD.perm = .rw ∧ Mem.inBounds blkD od (len + 1) = true

def StrcpyPost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧
  ∃ (bd bs : BlockId) (od os_ : Int64) (len : Nat) (raw : List MemByte),
    args = [.ptr bd od, .ptr bs os_] ∧ rv = .ptr bd od ∧
    m.strlenAt bs os_ = some len ∧ m.readBytes bs os_ (len + 1) = some raw ∧
    (∀ x, x ≠ bd → m'.blocks x = m.blocks x) ∧
    (∀ blk, m.blocks bd = some blk →
      ∃ blk', m'.blocks bd = some blk' ∧ BlockWrittenAt blk blk' od raw)

def strcpySpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "strcpy" = none)
    (hext : ∀ args m os out, ext "strcpy" args m os out ↔ ExtStringsStep "strcpy" args m os out) :
    CallSpec prog cfg ext :=
  CallSpec.of_rel "strcpy" [.ptr (.int .i8), .ptr (.const_ (.int .i8))] (.ptr (.int .i8)) false
    (ExtStringsOk "strcpy") StrcpyPre StrcpyPost hnfn
    (fun args m os ret m' os' => hext args m os (.ok ret m' os'))
    (fun args m os => hext args m os .ub)
    (fun {_ m _ _} bs _ habs hagree _ _ hpre => by
      rcases hpre with ⟨bd, bsrc, od, os_, len, raw, blkD, rfl, hs, hr, hdis, hbd, hp, hin⟩
      obtain ⟨_, hbs, _, _, _⟩ := strlenAt_spec hs
      have hns : bsrc ∉ bs := fun hm => by rw [habs bsrc hm] at hbs; cases hbs
      have hnd : bd ∉ bs := fun hm => by rw [habs bd hm] at hbd; cases hbd
      exact ⟨bd, bsrc, od, os_, len, raw, blkD, rfl,
        by rwa [strlenAt_of_blocks_eq (hagree bsrc hns)],
        by rwa [readBytes_of_blocks_eq (hagree bsrc hns)],
        hdis, (hagree bd hnd).trans hbd, hp, hin⟩)
    (fun {_ m m' _ _ _ _} bs _ habs hagree _ _
        ⟨bd0, _, od0, _, _, _, blkD, hargs0, _, _, _, hbd0, _, _⟩
        ⟨_, hle, bd, _, od, _, _, _, hargs, _, _, _, hne, hwr⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with h0 _; injection h0 with hbd _; subst bd0 od0
      have hnd : bd ∉ bs := fun hm => by rw [habs bd hm] at hbd0; cases hbd0
      refine ⟨hle, fun b hb blk hbm _ => ?_, fun b blk hbm hk => ?_⟩
      · have hneb : b ≠ bd := fun h => hnd (h ▸ hb)
        rw [hne b hneb, hbm]
      · by_cases hbe : b = bd
        · subst hbe
          obtain ⟨blk', hb', hwa⟩ := hwr blk hbm
          exact ⟨blk', hb', hwa.1.2.2.2.1 ▸ hk⟩
        · exact ⟨blk, (hne b hbe).trans hbm, hk⟩)
    (fun {m_clean m m_after os os' args rv} bs hnb habs hagree _ _
        ⟨bd0, bs0, od0, os0, _, _, blkD, hargs0, hs0, _, _, hbd0, _, _⟩
        ⟨hos, hle, bd, bsrc, od, os_, len, raw, hargs, hrv, hs, hr, hne, hwr⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with h0 h1; injection h0 with hbd hod; injection h1 with h2
      injection h2 with hbs hos0; subst bd0 bs0 od0 os0
      obtain ⟨_, hbs, _, _, _⟩ := strlenAt_spec hs0
      have hns : bsrc ∉ bs := fun hm => by rw [habs bsrc hm] at hbs; cases hbs
      have hnd : bd ∉ bs := fun hm => by rw [habs bd hm] at hbd0; cases hbd0
      refine ⟨hos, by rw [dropBlks_nextBlock]; exact Nat.le_trans hnb hle,
        bd, bsrc, od, os_, len, raw, hargs, hrv,
        by rwa [← strlenAt_of_blocks_eq (hagree bsrc hns)],
        by rwa [← readBytes_of_blocks_eq (hagree bsrc hns)], ?_, ?_⟩
      · intro x hx
        by_cases hxm : x ∈ bs
        · rw [dropBlks_blocks_mem _ _ hxm, habs x hxm]
        · rw [dropBlks_blocks_not_mem _ _ hxm, hne x hx, hagree x hxm]
      · intro blk hb
        obtain ⟨blk', hb', hwa⟩ := hwr blk ((hagree bd hnd).trans hb)
        exact ⟨blk', by rw [dropBlks_blocks_not_mem _ _ hnd]; exact hb', hwa⟩)
    (fun m os args hpre => by
      rcases hpre with ⟨bd, bsrc, od, os_, len, raw, blkD, rfl, hs, hr, hdis, hbd, hp, hin⟩
      obtain ⟨_, _, _, _, hraw_len⟩ := readBytes_spec hr
      obtain ⟨m0, hw0⟩ := writeBytes_eq_some hbd hp (by rwa [hraw_len])
      refine ⟨⟨.ptr bd od, m0, os, .strcpy_ok bd bsrc od os_ len raw m m0 os hs hr hdis hw0⟩,
        fun ret m' os' hok => ?_⟩
      obtain ⟨rfl, rfl, len', raw', hs', hr', hw'⟩ := extStringsOk_strcpy_inv hok
      rw [hs] at hs'; cases hs'
      rw [hr] at hr'; cases hr'
      obtain ⟨hnext, hne, _, blk0, blk1, hb0, _, _, hb1, hwa⟩ := writeBytes_spec hw'
      refine ⟨rfl, Nat.le_of_eq hnext.symm, bd, bsrc, od, os_, len, raw, rfl, rfl, hs, hr, hne,
        fun blk hb => ?_⟩
      rw [hb] at hb0; cases hb0; exact ⟨blk1, hb1, hwa⟩)

/-! ### 3.6 `atoi` -/

def AtoiPre (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ValidErrno m os ∧ ∃ (b : BlockId) (off : Int64) (len : Nat),
    args = [.ptr b off] ∧ m.strlenAt b off = some len

def AtoiPost (m : Mem) (os : OSState) (_ : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧ (∃ r : BitVec 32, rv = .int .i32 r) ∧
  (MemUnchanged m m' ∨ ErrnoOnlyPost m os m' os')

def atoiSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "atoi" = none)
    (hext : ∀ args m os out, ext "atoi" args m os out ↔ ExtStringsStep "atoi" args m os out) :
    CallSpec prog cfg ext :=
  CallSpec.of_rel "atoi" [.ptr (.const_ (.int .i8))] (.int .i32) false
    (ExtStringsOk "atoi") AtoiPre AtoiPost hnfn
    (fun args m os ret m' os' => hext args m os (.ok ret m' os'))
    (fun args m os => hext args m os .ub)
    (fun {_ m os _} bs _ habs hagree _ _ hpre => by
      rcases hpre with ⟨⟨eblk, he, hp, hk, hs⟩, b, off, len, rfl, hsl⟩
      have hen : os.errnoBlk ∉ bs := fun hm => by rw [habs _ hm] at he; cases he
      obtain ⟨_, hb, _, _, _⟩ := strlenAt_spec hsl
      have hbn : b ∉ bs := fun hm => by rw [habs _ hm] at hb; cases hb
      exact ⟨⟨eblk, (hagree _ hen).trans he, hp, hk, hs⟩, b, off, len, rfl,
        by rwa [strlenAt_of_blocks_eq (hagree _ hbn)]⟩)
    (fun {_ m m' _ _ _ _} bs _ habs hagree _ _ ⟨herr, _⟩ ⟨_, _, _, hmem⟩ => by
      rcases hmem with hu | herr_p
      · exact ⟨hu.post_stack.1, fun b _ blk hbm hk => hu.post_stack.2 b blk hbm hk,
          fun b blk hbm hk => ⟨blk, hu.post_stack.2 b blk hbm hk, hk⟩⟩
      · exact herr_p.post_stack herr bs habs hagree)
    (fun {m_clean m m_after os os' args rv} bs hnb habs hagree _ _ _
        ⟨hos, hle, hr, hmem⟩ => by
      refine ⟨hos, by rw [dropBlks_nextBlock]; exact Nat.le_trans hnb hle, hr, ?_⟩
      rcases hmem with hu | herr_p
      · exact .inl (MemUnchanged.post_drop hnb habs hagree hu)
      · exact .inr (ErrnoOnlyPost.post_drop bs hnb habs hagree herr_p))
    (fun m os args hpre => by
      rcases hpre with ⟨_, b, off, len, rfl, hsl⟩
      refine ⟨⟨.int .i32 0, m, os, .atoi_ok b off len 0 m m os hsl (.inl rfl)⟩,
        fun ret m' os' hok => ?_⟩
      obtain ⟨rfl, hr, hm⟩ := extStringsOk_atoi_inv hok
      rcases hm with rfl | herr
      · exact ⟨rfl, Nat.le_refl _, hr, .inl (MemUnchanged.refl _)⟩
      · have hep := ErrnoOnlyPost.of_writeErrno herr
        exact ⟨rfl, hep.2.1, hr, .inr hep⟩)

/-! ### 3.7 `sscanf(p, "%02x", &c)` -/

def SscanfHexPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (bs bf bc : BlockId) (os_ of_ oc : Int64) (len : Nat),
    args = [.ptr bs os_, .ptr bf of_, .ptr bc oc] ∧
    m.strlenAt bs os_ = some len ∧
    m.readBytes bf of_ 5 = some (("%02x".toUTF8.data.toList ++ [0]).map MemByte.byte) ∧
    TypedCell [] m (.ptr bc oc) (.int .u32)

def SscanfHexPost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧
  ∃ (bs bf bc : BlockId) (os_ of_ oc : Int64),
    args = [.ptr bs os_, .ptr bf of_, .ptr bc oc] ∧
    ((∃ r : BitVec 32, rv = .int .i32 r ∧ r.toInt ≠ 1 ∧ MemUnchanged m m') ∨
     (rv = .int .i32 1 ∧ (∀ x, x ≠ bc → m'.blocks x = m.blocks x) ∧
      ∃ v : BitVec 32, ∀ blk, m.blocks bc = some blk →
        ∃ blk', m'.blocks bc = some blk' ∧ BlockWrittenAt blk blk' oc (Mem.encodeInt .u32 v)))

private theorem writeVal_u32_writeBytes {m m' : Mem} {b : BlockId} {off : Int64} {v : BitVec 32}
    (hw : Sem.writeVal m b off (.int .u32) (.int .u32 v) = some m') :
    m.writeBytes b off (Mem.encodeInt .u32 v) = some m' := by
  unfold Sem.writeVal at hw
  simp only [CTy.isConst, Bool.not_false, guard_true, CTy.unqual, CTy.intKind?,
    valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits,
    bind, Option.bind] at hw
  have hbv : BitVec.ofInt 32 (v.toNat : Int) = v := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
    have hlt := v.isLt; change ((v.toNat : Int) % (2 ^ 32 : Int)).toNat = v.toNat; omega
  rw [hbv] at hw
  cases hb : m.blocks b with
  | none => simp [hb] at hw
  | some blk =>
    simp only [hb] at hw
    cases hal : Mem.isAligned blk off IntKind.u32.align with
    | false =>
      simp only [hal, Bool.false_eq_true, guard, ↓reduceIte, failure, Alternative.failure] at hw
      cases hw
    | true => simpa [hal] using hw

def sscanfHexSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "sscanf" = none)
    (hext : ∀ args m os out, ext "sscanf" args m os out ↔ ExtStringsStep "sscanf" args m os out) :
    CallSpec prog cfg ext :=
  CallSpec.of_rel "sscanf" [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))] (.int .i32) true
    (ExtStringsOk "sscanf") SscanfHexPre SscanfHexPost hnfn
    (fun args m os ret m' os' => hext args m os (.ok ret m' os'))
    (fun args m os => hext args m os .ub)
    (fun {_ m _ _} bs _ habs hagree _ _ hpre => by
      rcases hpre with ⟨bstr, bf, bc, os_, of_, oc, len, rfl, hs, hf, hc⟩
      obtain ⟨_, hbs, _, _, _⟩ := strlenAt_spec hs
      obtain ⟨_, hbf, _, _⟩ := readBytes_spec hf
      obtain ⟨bc', oc', blkC, hptr, hbc, hp, hin, hal⟩ := hc
      injection hptr with h1 h2; subst bc' oc'
      have hns : bstr ∉ bs := fun hm => by rw [habs bstr hm] at hbs; cases hbs
      have hnf : bf ∉ bs := fun hm => by rw [habs bf hm] at hbf; cases hbf
      have hnc : bc ∉ bs := fun hm => by rw [habs bc hm] at hbc; cases hbc
      exact ⟨bstr, bf, bc, os_, of_, oc, len, rfl,
        by rwa [strlenAt_of_blocks_eq (hagree bstr hns)],
        by rwa [readBytes_of_blocks_eq (hagree bf hnf)],
        bc, oc, blkC, rfl, (hagree bc hnc).trans hbc, hp, hin, hal⟩)
    (fun {_ m m' _ _ _ _} bs _ habs hagree _ _
        ⟨_, _, bc0, _, _, oc0, _, hargs0, _, _, hc0⟩
        ⟨_, hle, bstr, bf, bc, os_, of_, oc, hargs, hcases⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with _ h1; injection h1 with _ h2; injection h2 with h3
      injection h3 with hbc _; subst bc0 oc0
      obtain ⟨bc', oc', blkC, hptr, hbc0, _, _, _⟩ := hc0
      injection hptr with h1 _; subst bc'
      have hnc : bc ∉ bs := fun hm => by rw [habs bc hm] at hbc0; cases hbc0
      rcases hcases with ⟨_, _, _, hmem⟩ | ⟨_, hne, _, hwr⟩
      · exact ⟨hmem.post_stack.1, fun b _ blk hbm hk => hmem.post_stack.2 b blk hbm hk,
          fun b blk hbm hk => ⟨blk, hmem.post_stack.2 b blk hbm hk, hk⟩⟩
      · refine ⟨hle, fun b hb blk hbm _ => ?_, fun b blk hbm hk => ?_⟩
        · have hneb : b ≠ bc := fun h => hnc (h ▸ hb)
          rw [hne b hneb, hbm]
        · by_cases hbe : b = bc
          · subst hbe
            obtain ⟨blk', hb', hwa⟩ := hwr blk hbm
            exact ⟨blk', hb', hwa.1.2.2.2.1 ▸ hk⟩
          · exact ⟨blk, (hne b hbe).trans hbm, hk⟩)
    (fun {m_clean m m_after os os' args rv} bs hnb habs hagree _ _
        ⟨_, _, bc0, _, _, oc0, _, hargs0, _, _, hc0⟩
        ⟨hos, hle, bstr, bf, bc, os_, of_, oc, hargs, hcases⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with _ h1; injection h1 with _ h2; injection h2 with h3
      injection h3 with hbc _; subst bc0 oc0
      obtain ⟨bc', oc', blkC, hptr, hbc0, _, _, _⟩ := hc0
      injection hptr with h1 _; subst bc'
      have hnc : bc ∉ bs := fun hm => by rw [habs bc hm] at hbc0; cases hbc0
      refine ⟨hos, by rw [dropBlks_nextBlock]; exact Nat.le_trans hnb hle,
        bstr, bf, bc, os_, of_, oc, hargs, ?_⟩
      rcases hcases with ⟨r, hrv, hne1, hmem⟩ | ⟨hrv, hne, v, hwr⟩
      · exact .inl ⟨r, hrv, hne1, MemUnchanged.post_drop hnb habs hagree hmem⟩
      · refine .inr ⟨hrv, fun x hx => ?_, v, fun blk hb => ?_⟩
        · by_cases hxm : x ∈ bs
          · rw [dropBlks_blocks_mem _ _ hxm, habs x hxm]
          · rw [dropBlks_blocks_not_mem _ _ hxm, hne x hx, hagree x hxm]
        · obtain ⟨blk', hb', hwa⟩ := hwr blk ((hagree bc hnc).trans hb)
          exact ⟨blk', by rw [dropBlks_blocks_not_mem _ _ hnc]; exact hb', hwa⟩)
    (fun m os args hpre => by
      rcases hpre with ⟨bstr, bf, bc, os_, of_, oc, len, rfl, hs, hf, hc⟩
      refine ⟨⟨.int .i32 0, m, os, .sscanf_hex_fail bstr bf bc os_ of_ oc len 0 m os hs hf hc
        (by decide)⟩, fun ret m' os' hok => ?_⟩
      obtain ⟨rfl, hcases⟩ := extStringsOk_sscanf_inv hok
      rcases hcases with ⟨r, rfl, hne1, rfl⟩ | ⟨rfl, v, hw⟩
      · exact ⟨rfl, Nat.le_refl _, bstr, bf, bc, os_, of_, oc, rfl,
          .inl ⟨r, rfl, hne1, MemUnchanged.refl _⟩⟩
      · have hwb := writeVal_u32_writeBytes hw
        obtain ⟨hnext, hne, _, blk0, blk1, hb0, _, _, hb1, hwa⟩ := writeBytes_spec hwb
        refine ⟨rfl, Nat.le_of_eq hnext.symm, bstr, bf, bc, os_, of_, oc, rfl,
          .inr ⟨rfl, hne, v, fun blk hb => ?_⟩⟩
        rw [hb] at hb0; cases hb0; exact ⟨blk1, hb1, hwa⟩)

/-! ### 3.8 `RTMP_Log` (modular external boundary for standalone `parseurlTU`) -/

def RtmpLogPre (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ValidErrno m os ∧ ∃ (lvl : BitVec 32) (bf : BlockId) (of_ : Int64) (rest : List Val),
    args = .int .i32 lvl :: .ptr bf of_ :: rest ∧ Libc.printfFmtOk m bf of_

def RtmpLogPost (m : Mem) (os : OSState) (_ : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧
  (MemUnchanged m m' ∨ ErrnoOnlyPost m os m' os')

def rtmpLogSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "RTMP_Log" = none)
    (hext : ∀ args m os out, ext "RTMP_Log" args m os out ↔ LogCallStep args m os out) :
    CallSpec prog cfg ext :=
  CallSpec.of_rel "RTMP_Log" [.int .i32, .ptr (.const_ (.int .i8))] .void true
    LogCallOk RtmpLogPre RtmpLogPost hnfn
    (fun args m os ret m' os' => hext args m os (.ok ret m' os'))
    (fun args m os => hext args m os .ub)
    (fun {_ m os _} bs _ habs hagree _ _ hpre => by
      rcases hpre with ⟨⟨eblk, he, hp, hk, hs⟩, lvl, bf, of_, rest, rfl, hfmt⟩
      have hen : os.errnoBlk ∉ bs := fun hm => by rw [habs _ hm] at he; cases he
      obtain ⟨flen, rawFmt, fmtBytes, hslen, hrf, hcf, hpn⟩ := hfmt
      obtain ⟨_, hbf, _, _, _⟩ := strlenAt_spec hslen
      have hfn : bf ∉ bs := fun hm => by rw [habs _ hm] at hbf; cases hbf
      exact ⟨⟨eblk, (hagree _ hen).trans he, hp, hk, hs⟩, lvl, bf, of_, rest, rfl,
        printfFmtOk_of_blocks_eq (hagree _ hfn) ⟨flen, rawFmt, fmtBytes, hslen, hrf, hcf, hpn⟩⟩)
    (fun {_ m m' _ _ _ _} bs _ habs hagree _ _ ⟨herr, _⟩ ⟨_, _, _, hmem⟩ => by
      rcases hmem with hu | herr_p
      · exact ⟨hu.post_stack.1, fun b _ blk hbm hk => hu.post_stack.2 b blk hbm hk,
          fun b blk hbm hk => ⟨blk, hu.post_stack.2 b blk hbm hk, hk⟩⟩
      · exact herr_p.post_stack herr bs habs hagree)
    (fun {m_clean m m_after os os' args rv} bs hnb habs hagree _ _ _
        ⟨hrv, hos, hle, hmem⟩ => by
      refine ⟨hrv, hos, by rw [dropBlks_nextBlock]; exact Nat.le_trans hnb hle, ?_⟩
      rcases hmem with hu | herr_p
      · exact .inl (MemUnchanged.post_drop hnb habs hagree hu)
      · exact .inr (ErrnoOnlyPost.post_drop bs hnb habs hagree herr_p))
    (fun m os args hpre => by
      rcases hpre with ⟨_, lvl, bf, of_, rest, rfl, hfmt⟩
      refine ⟨⟨.void, m, os, lvl, bf, of_, rest, rfl, hfmt, rfl, rfl, .inl rfl⟩,
        fun ret m' os' hok => ?_⟩
      obtain ⟨_, _, _, _, _, _, rfl, rfl, hm⟩ := hok
      rcases hm with rfl | ⟨e, herr⟩
      · exact ⟨rfl, rfl, Nat.le_refl _, .inl (MemUnchanged.refl _)⟩
      · have hep := ErrnoOnlyPost.of_writeErrno herr
        exact ⟨rfl, rfl, hep.2.1, .inr hep⟩)

/-! ## 4. `AVal` Layout, `TypedCell` Preservation, and Field-Write Helpers -/

/-- Struct layout facts for `struct AVal { char *av_val; int av_len; };`. -/
structure AValLayout (tags : TypeEnv) : Prop where
  size : sizeofTy tags (.structTy "AVal") = 16
  align : alignofTy tags (.structTy "AVal") = 8
  valField : fieldLayout? tags (.structTy "AVal") "av_val" = some (0, .ptr (.int .i8))
  lenField : fieldLayout? tags (.structTy "AVal") "av_len" = some (8, .int .i32)

/-- `TypedCell` is preserved whenever its block metadata (`size`, `align`, `perm`, `kind`, `baseAddr`) is unchanged. -/
theorem typedCell_of_block_meta {tags : TypeEnv} {m m' : Mem} {p : Val} {ty : CTy}
    (hc : TypedCell tags m p ty)
    (hmeta : ∀ b blk, m.blocks b = some blk →
      ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    TypedCell tags m' p ty := by
  obtain ⟨b, off, blk, rfl, hb, hp, hin, hal⟩ := hc
  obtain ⟨blk', hb', hsz, _, hp_eq, _, hba⟩ := hmeta b blk hb
  refine ⟨b, off, blk', rfl, hb', hp_eq ▸ hp, ?_, ?_⟩
  · rw [inBounds_iff] at hin ⊢
    rw [hsz]; exact hin
  · unfold Mem.isAligned at hal ⊢
    rw [hba]; exact hal

theorem typedCell_of_blocks_eq {tags : TypeEnv} {m m' : Mem} {p : Val} {ty : CTy}
    (hc : TypedCell tags m p ty)
    (heq : ∀ b, m.blocks b ≠ none → m'.blocks b = m.blocks b) :
    TypedCell tags m' p ty := by
  obtain ⟨b, off, blk, rfl, hb, hp, hin, hal⟩ := hc
  have hb' : m'.blocks b = some blk := (heq b (by rw [hb]; simp)).trans hb
  exact ⟨b, off, blk, rfl, hb', hp, hin, hal⟩

theorem typedCell_of_writeBytes {tags : TypeEnv} {m m' : Mem} {p : Val} {ty : CTy}
    {bw : BlockId} {ow : Int64} {bs : List MemByte}
    (hc : TypedCell tags m p ty) (hw : m.writeBytes bw ow bs = some m') :
    TypedCell tags m' p ty := by
  apply typedCell_of_block_meta hc
  intro b blk hb
  by_cases hbe : b = bw
  · subst hbe
    obtain ⟨_, _, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hw
    rw [hb] at hb0; cases hb0
    exact ⟨blk', hb', hwa.1⟩
  · exact ⟨blk, (writeBytes_blocks_ne hw hbe).trans hb, rfl, rfl, rfl, rfl, rfl⟩

/-- `readBytes` is preserved by any `writeBytes` whose range is disjoint from `[off, off + n)`. -/
theorem readBytes_preserve_writeBytes_disjoint {m m' : Mem} {b bw : BlockId} {off ow : Int64}
    {n : Nat} {bs : List MemByte}
    (hw : m.writeBytes bw ow bs = some m')
    (hdis : DisjointRange (.ptr bw ow) bs.length (.ptr b off) n) :
    m'.readBytes b off n = m.readBytes b off n := by
  by_cases hbe : b = bw
  · subst hbe
    obtain ⟨_, _, _, blk0, blk', hb0, _, hinw, hb', hwa⟩ := writeBytes_spec hw
    have h0w : 0 ≤ ow.toInt := (inBounds_iff.mp hinw).1
    have hdis' := hdis b ow b off rfl rfl
    have hrange : ow.toInt + (bs.length : Int) ≤ off.toInt ∨
        off.toInt + (n : Int) ≤ ow.toInt := by
      rcases hdis' with hne | h1 | h2
      · exact False.elim (hne rfl)
      · exact .inl h1
      · exact .inr h2
    have hsz : blk'.size = blk0.size := hwa.1.1
    have hib : Mem.inBounds blk' off n = Mem.inBounds blk0 off n := by
      simp only [Mem.inBounds, hsz]
    unfold Mem.readBytes
    rw [hb0, hb']
    simp only [bind, Option.bind, hib]
    cases hin : Mem.inBounds blk0 off n with
    | false => rfl
    | true =>
      have h0 : 0 ≤ off.toInt := (inBounds_iff.mp hin).1
      simp only [guard_true, pure, Pure.pure, Option.some.injEq]
      apply List.map_congr_left
      intro i hi
      have hilt : i < n := List.mem_range.mp hi
      rw [hwa.2 (off.toInt.toNat + i)]
      have hnot : ¬ (ow.toInt.toNat ≤ off.toInt.toNat + i ∧
          off.toInt.toNat + i < ow.toInt.toNat + bs.length) := by
        rcases hrange with h1 | h2
        · intro ⟨_, hlt2⟩; omega
        · intro ⟨hge1, _⟩; omega
      simp only [hnot, ↓reduceIte]
  · exact readBytes_of_blocks_eq (writeBytes_blocks_ne hw hbe)

theorem readVal_preserve_writeBytes_disjoint_int {tags : TypeEnv} {m m' : Mem} {b bw : BlockId}
    {off ow : Int64} {k : IntKind} {bs : List MemByte}
    (hw : m.writeBytes bw ow bs = some m')
    (hdis : DisjointRange (.ptr bw ow) bs.length (.ptr b off) k.bytes) :
    Sem.readVal tags m' b off (.int k) = Sem.readVal tags m b off (.int k) := by
  by_cases hbe : b = bw
  · subst hbe
    obtain ⟨_, _, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hw
    have hal : Mem.isAligned blk' off k.align = Mem.isAligned blk0 off k.align := by
      unfold Mem.isAligned; rw [hwa.1.2.2.2.2]
    unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hb0, hb', hal, bind, Option.bind]
    rw [readBytes_preserve_writeBytes_disjoint hw hdis]
  · unfold Sem.readVal Mem.readBytes
    simp [writeBytes_blocks_ne hw hbe]

theorem readVal_preserve_writeBytes_disjoint_ptr {tags : TypeEnv} {m m' : Mem} {b bw : BlockId}
    {off ow : Int64} {el : CTy} {bs : List MemByte}
    (hw : m.writeBytes bw ow bs = some m')
    (hdis : DisjointRange (.ptr bw ow) bs.length (.ptr b off) 8) :
    Sem.readVal tags m' b off (.ptr el) = Sem.readVal tags m b off (.ptr el) := by
  by_cases hbe : b = bw
  · subst hbe
    obtain ⟨_, _, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hw
    have hal : Mem.isAligned blk' off 8 = Mem.isAligned blk0 off 8 := by
      unfold Mem.isAligned; rw [hwa.1.2.2.2.2]
    unfold Sem.readVal
    simp only [CTy.unqual, hb0, hb', hal, bind, Option.bind]
    rw [readBytes_preserve_writeBytes_disjoint hw hdis]
  · unfold Sem.readVal Mem.readBytes
    simp [writeBytes_blocks_ne hw hbe]

/-- Writing `AVal.av_val` (at offset `oo + 0`, 8 bytes) on a valid `TypedCell` succeeds,
returns the written pointer/null via `readField?`, and preserves `av_len` (at `oo + 8`, 4 bytes)
as well as all blocks `≠ bo` and all disjoint byte ranges! -/
theorem writeAVal_val {tags : TypeEnv} (hl : AValLayout tags) {m : Mem} {bo : BlockId} {oo : Int64}
    (hc : TypedCell tags m (.ptr bo oo) (.structTy "AVal"))
    {v : Val} (hv : v = .null ∨ ∃ b o, v = .ptr b o) :
    ∃ bs m', bs.length = 8 ∧ m.writeBytes bo oo bs = some m' ∧
      Sem.writeVal m bo oo (.ptr (.int .i8)) v = some m' ∧
      readField? tags m' (.ptr bo oo) "AVal" "av_val" = some v ∧
      readField? tags m' (.ptr bo oo) "AVal" "av_len" =
        readField? tags m (.ptr bo oo) "AVal" "av_len" ∧
      TypedCell tags m' (.ptr bo oo) (.structTy "AVal") := by
  obtain ⟨bo', oo', blk, hptr, hb, hp, hin, hal⟩ := hc
  injection hptr with h1 h2; subst bo' oo'
  rw [hl.align] at hal
  rw [hl.size] at hin
  have h0 : 0 ≤ oo.toInt := (inBounds_iff.mp hin).1
  have hbd : oo.toInt.toNat + 16 ≤ blk.size := (inBounds_iff.mp hin).2
  have hin8 : Mem.inBounds blk oo 8 = true := inBounds_iff.mpr ⟨h0, by omega⟩
  have hlim8 : oo.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hdis_len : DisjointRange (.ptr bo oo) 8 (.ptr bo (Int64.ofInt (oo.toInt + (8 : Nat)))) 4 := by
    intro b1 o1 b2 o2 hp1 hp2
    injection hp1 with _ ho1; injection hp2 with _ ho2; subst o1 o2
    rw [int64_ofInt_add_toInt h0 hlim8]; exact .inr (.inl (by omega))
  rcases hv with rfl | ⟨pb, po, rfl⟩
  · have hin_bs : Mem.inBounds blk oo Mem.encodeNull.length = true := by simpa using hin8
    obtain ⟨m', hwb⟩ := writeBytes_eq_some hb hp hin_bs
    obtain ⟨_, _, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hwb
    rw [hb] at hb0; cases hb0
    have hal' : Mem.isAligned blk' oo 8 = true := by
      unfold Mem.isAligned at hal ⊢; rw [hwa.1.2.2.2.2]; exact hal
    have hrd : m'.readBytes bo oo 8 = some Mem.encodeNull := by
      simpa using readBytes_writeBytes_same hb hwb
    have hwv : Sem.writeVal m bo oo (.ptr (.int .i8)) .null = some m' := by
      unfold Sem.writeVal; simp [CTy.isConst, CTy.unqual, hb, hal, hwb]
    have hrv : readField? tags m' (.ptr bo oo) "AVal" "av_val" = some .null := by
      unfold readField?; simp only [hl.valField, bind, Option.bind]
      have ho0 : Int64.ofInt (oo.toInt + (0 : Nat)) = oo := by
        rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
      rw [ho0]; unfold Sem.readVal
      simp [CTy.unqual, hb', hal', hrd, decodePtr_encodeNull]
    have hrl : readField? tags m' (.ptr bo oo) "AVal" "av_len" =
        readField? tags m (.ptr bo oo) "AVal" "av_len" := by
      unfold readField?; simp only [hl.lenField, bind, Option.bind]
      exact readVal_preserve_writeBytes_disjoint_int hwb hdis_len
    exact ⟨Mem.encodeNull, m', rfl, hwb, hwv, hrv, hrl,
      (typedCell_of_writeBytes ⟨bo, oo, blk, rfl, hb, hp, by rw [hl.size]; exact hin,
        by rw [hl.align]; exact hal⟩ hwb)⟩
  · have hin_bs : Mem.inBounds blk oo (Mem.encodePtr pb po).length = true := by simpa using hin8
    obtain ⟨m', hwb⟩ := writeBytes_eq_some hb hp hin_bs
    obtain ⟨_, _, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hwb
    rw [hb] at hb0; cases hb0
    have hal' : Mem.isAligned blk' oo 8 = true := by
      unfold Mem.isAligned at hal ⊢; rw [hwa.1.2.2.2.2]; exact hal
    have hrd : m'.readBytes bo oo 8 = some (Mem.encodePtr pb po) := by
      simpa using readBytes_writeBytes_same hb hwb
    have hwv : Sem.writeVal m bo oo (.ptr (.int .i8)) (.ptr pb po) = some m' := by
      unfold Sem.writeVal; simp [CTy.isConst, CTy.unqual, hb, hal, hwb]
    have hrv : readField? tags m' (.ptr bo oo) "AVal" "av_val" = some (.ptr pb po) := by
      unfold readField?; simp only [hl.valField, bind, Option.bind]
      have ho0 : Int64.ofInt (oo.toInt + (0 : Nat)) = oo := by
        rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
      rw [ho0]; unfold Sem.readVal
      simp [CTy.unqual, hb', hal', hrd, decodePtr_encodePtr]
    have hrl : readField? tags m' (.ptr bo oo) "AVal" "av_len" =
        readField? tags m (.ptr bo oo) "AVal" "av_len" := by
      unfold readField?; simp only [hl.lenField, bind, Option.bind]
      exact readVal_preserve_writeBytes_disjoint_int hwb hdis_len
    exact ⟨Mem.encodePtr pb po, m', encodePtr_length pb po, hwb, hwv, hrv, hrl,
      (typedCell_of_writeBytes ⟨bo, oo, blk, rfl, hb, hp, by rw [hl.size]; exact hin,
        by rw [hl.align]; exact hal⟩ hwb)⟩

/-- Writing `AVal.av_len` (at offset `oo + 8`, 4 bytes) on a valid `TypedCell` succeeds,
returns the written `i32` via `readField?`, and preserves `av_val` (at `oo + 0`, 8 bytes)! -/
theorem writeAVal_len {tags : TypeEnv} (hl : AValLayout tags) {m : Mem} {bo : BlockId} {oo : Int64}
    (hc : TypedCell tags m (.ptr bo oo) (.structTy "AVal")) (v : BitVec 32) :
    let off8 := Int64.ofInt (oo.toInt + (8 : Nat))
    ∃ bs m', bs.length = 4 ∧ m.writeBytes bo off8 bs = some m' ∧
      Sem.writeVal m bo off8 (.int .i32) (.int .i32 v) = some m' ∧
      readField? tags m' (.ptr bo oo) "AVal" "av_len" = some (.int .i32 v) ∧
      readField? tags m' (.ptr bo oo) "AVal" "av_val" =
        readField? tags m (.ptr bo oo) "AVal" "av_val" ∧
      TypedCell tags m' (.ptr bo oo) (.structTy "AVal") := by
  intro off8
  obtain ⟨bo', oo', blk, hptr, hb, hp, hin, hal⟩ := hc
  injection hptr with h1 h2; subst bo' oo'
  rw [hl.align] at hal
  rw [hl.size] at hin
  have h0 : 0 ≤ oo.toInt := (inBounds_iff.mp hin).1
  have hbd : oo.toInt.toNat + 16 ≤ blk.size := (inBounds_iff.mp hin).2
  have hlim8 : oo.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have ho8_i : off8.toInt = oo.toInt + 8 := int64_ofInt_add_toInt h0 hlim8
  have ho8_n : off8.toInt.toNat = oo.toInt.toNat + 8 := int64_ofInt_add_toNat h0 hlim8
  have hal4 : Mem.isAligned blk off8 4 = true := by
    unfold Mem.isAligned at hal ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    refine ⟨⟨by omega, by decide⟩, ?_⟩
    rw [ho8_n]; omega
  have hin4 : Mem.inBounds blk off8 (Mem.encodeInt .i32 v).length = true := by
    rw [encodeInt_length .i32 v]
    exact inBounds_iff.mpr ⟨by omega, by rw [ho8_n]; change oo.toInt.toNat + 8 + 4 ≤ blk.size; omega⟩
  obtain ⟨m', hwb⟩ := writeBytes_eq_some hb hp hin4
  obtain ⟨_, _, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hwb
  rw [hb] at hb0; cases hb0
  have hal4' : Mem.isAligned blk' off8 4 = true := by
    unfold Mem.isAligned at hal4 ⊢; rw [hwa.1.2.2.2.2]; exact hal4
  have hbv : BitVec.ofInt 32 v.toInt = v := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (BitVec.le_toInt v) (@BitVec.toInt_lt 32 v)
  have hal4_eq : Mem.isAligned blk off8 IntKind.i32.align = true := hal4
  have hal4'_eq : Mem.isAligned blk' off8 IntKind.i32.align = true := hal4'
  have hwv : Sem.writeVal m bo off8 (.int .i32) (.int .i32 v) = some m' := by
    unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?,
      hal4_eq, valAsInt?, IntKind.signed, ↓reduceIte, IntKind.bits, hbv,
      bind, Option.bind, hwb]
  have hrd : m'.readBytes bo off8 4 = some (Mem.encodeInt .i32 v) := by
    have h1 := readBytes_writeBytes_same hb hwb
    rwa [encodeInt_length .i32 v] at h1
  have hrl : readField? tags m' (.ptr bo oo) "AVal" "av_len" = some (.int .i32 v) := by
    unfold readField?; simp only [hl.lenField, bind, Option.bind]
    unfold Sem.readVal
    have h4 : IntKind.i32.bytes = 4 := rfl
    simp only [CTy.unqual, CTy.intKind?, hb', bind, Option.bind, pure, Pure.pure]
    dsimp only [off8] at hal4'_eq hrd
    rw [hal4'_eq, h4, hrd]
    simp only [guard_true, decodeInt_encodeInt .i32 v]
  have hdis_val : DisjointRange (.ptr bo off8) 4 (.ptr bo oo) 8 := by
    intro b1 o1 b2 o2 hp1 hp2
    injection hp1 with _ ho1; injection hp2 with _ ho2; subst o1 o2
    rw [ho8_i]; exact .inr (.inr (by omega))
  have hrv : readField? tags m' (.ptr bo oo) "AVal" "av_val" =
      readField? tags m (.ptr bo oo) "AVal" "av_val" := by
    unfold readField?; simp only [hl.valField, bind, Option.bind]
    have ho0 : Int64.ofInt (oo.toInt + (0 : Nat)) = oo := by
      rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
    rw [ho0]
    exact readVal_preserve_writeBytes_disjoint_ptr hwb (by
      rw [encodeInt_length .i32 v]; exact hdis_val)
  exact ⟨Mem.encodeInt .i32 v, m', encodeInt_length .i32 v, hwb, hwv, hrl, hrv,
    (typedCell_of_writeBytes ⟨bo, oo, blk, rfl, hb, hp, by rw [hl.size]; exact hin,
      by rw [hl.align]; exact hal⟩ hwb)⟩

/-- Writing a 32-bit integer (`i32` or `u32`) to a valid `TypedCell` succeeds and updates it. -/
theorem writeCell_int32 {tags : TypeEnv} {k : IntKind} (hk : k = .i32 ∨ k = .u32)
    {m : Mem} {b : BlockId} {off : Int64}
    (hc : TypedCell tags m (.ptr b off) (.int k)) (v : BitVec k.bits) :
    ∃ bs m', bs.length = 4 ∧ m.writeBytes b off bs = some m' ∧
      Sem.writeVal m b off (.int k) (.int k v) = some m' ∧
      Sem.readVal tags m' b off (.int k) = some (.int k v) ∧
      TypedCell tags m' (.ptr b off) (.int k) := by
  obtain ⟨b', off', blk, hptr, hb, hp, hin, hal⟩ := hc
  injection hptr with h1 h2; subst b' off'
  have hsz4 : sizeofTy tags (.int k) = 4 := by
    rw [sizeofTy_int]; rcases hk with rfl | rfl <;> rfl
  have hal4 : alignofTy tags (.int k) = 4 := by
    rw [alignofTy_int]; rcases hk with rfl | rfl <;> rfl
  have hk_bytes : k.bytes = 4 := by rcases hk with rfl | rfl <;> rfl
  have hk_align : k.align = 4 := by rcases hk with rfl | rfl <;> rfl
  rw [hal4] at hal; rw [hsz4] at hin
  have hin_bs : Mem.inBounds blk off (Mem.encodeInt k v).length = true := by
    rw [encodeInt_length k v, hk_bytes]; exact hin
  obtain ⟨m', hwb⟩ := writeBytes_eq_some hb hp hin_bs
  obtain ⟨_, _, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hwb
  rw [hb] at hb0; cases hb0
  have hal' : Mem.isAligned blk' off 4 = true := by
    unfold Mem.isAligned at hal ⊢; rw [hwa.1.2.2.2.2]; exact hal
  have hbv : BitVec.ofInt k.bits (if k.signed then v.toInt else (v.toNat : Int)) = v := by
    rcases hk with rfl | rfl
    · simp only [IntKind.signed, ↓reduceIte, IntKind.bits]
      apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (BitVec.le_toInt v) (@BitVec.toInt_lt 32 v)
    · simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
      have hlt : v.toNat < 2 ^ 32 := v.isLt
      change ((v.toNat : Int) % (2 ^ 32 : Int)).toNat = v.toNat; omega
  have hal_k : Mem.isAligned blk off k.align = true := by rw [hk_align]; exact hal
  have hal'_k : Mem.isAligned blk' off k.align = true := by rw [hk_align]; exact hal'
  have hwv : Sem.writeVal m b off (.int k) (.int k v) = some m' := by
    unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?,
      hal_k, valAsInt?, hbv, bind, Option.bind, hwb]
  have hrd : m'.readBytes b off k.bytes = some (Mem.encodeInt k v) := by
    have h1 := readBytes_writeBytes_same hb hwb
    rwa [encodeInt_length k v] at h1
  have hrv : Sem.readVal tags m' b off (.int k) = some (.int k v) := by
    unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hal'_k, guard_true, hb', hrd,
      decodeInt_encodeInt k v, bind, Option.bind, pure, Pure.pure]
  exact ⟨Mem.encodeInt k v, m', by rw [encodeInt_length, hk_bytes], hwb, hwv, hrv,
    typedCell_of_writeBytes ⟨b, off, blk, rfl, hb, hp, by rw [hsz4]; exact hin,
      by rw [hal4]; exact hal⟩ hwb⟩

/-! ## 5. `char *` / `const char *` Pointer Arithmetic, Difference, Comparison, and Byte Writes -/

/-- In-bounds `char *` / `const char *` pointer addition under any `PointerConfig`. -/
theorem evalPtrAdd_i8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {el : CTy} {idx : Int} (hel : el.unqual = .int .i8)
    (hb : m.blocks b = some blk) (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ blk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) el idx = some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  have hsz : max (1 : Int) (sizeofTy tags el : Int) = 1 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_int]; rfl
  unfold Sem.evalPtrAdd
  by_cases h0 : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [h0, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, Int.add_zero, int64_ofInt_toInt_self]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, hb, hsz, Int.mul_one, bind, Option.bind]
    simp only [hlo, hhi, decide_true, Bool.and_self, guard, ↓reduceIte, pure, Pure.pure]

/-- In-bounds `char *` / `const char *` pointer subtraction within the same block. -/
theorem evalPtrDiff_i8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId}
    {o1 o2 : Int64} {blk : Block} {el : CTy} (hel : el.unqual = .int .i8)
    (hb : m.blocks b = some blk)
    (ho1 : 0 ≤ o1.toInt ∧ o1.toInt ≤ blk.size)
    (ho2 : 0 ≤ o2.toInt ∧ o2.toInt ≤ blk.size) :
    Sem.evalPtrDiff cfg tags m (.ptr b o1) (.ptr b o2) el =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits (o1.toInt - o2.toInt))) := by
  have hsz : (sizeofTy tags el : Int) = 1 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_int]; rfl
  have hlim : ptrDiffLimit = 2 ^ 63 := rfl
  have hblt : (blk.size : Int) < 2 ^ 63 := by have := blk.sizeLt; omega
  have hmax : max (1 : Int) (1 : Int) = 1 := rfl
  unfold Sem.evalPtrDiff
  simp only [hb, beq_self_eq_true, hsz, hmax, bind, Option.bind]
  have hok : (decide (0 ≤ o1.toInt) && decide (o1.toInt ≤ ↑blk.size) &&
      decide (0 ≤ o2.toInt) && decide (o2.toInt ≤ ↑blk.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨ho1.1, ho1.2⟩, ho2.1⟩, ho2.2⟩
  simp only [hok, guard_true, Int.emod_one, beq_self_eq_true, Int.ediv_one]
  unfold Sem.ofIntExact
  have hmin : IntKind.i64.minVal = -(2 ^ 63 : Int) := rfl
  have hmaxv : IntKind.i64.maxVal = 2 ^ 63 - 1 := rfl
  have hrange : (IntKind.i64.minVal ≤ o1.toInt - o2.toInt ∧
      o1.toInt - o2.toInt ≤ IntKind.i64.maxVal) := by omega
  simp [IntKind.inRange, hrange]

/-- Storing a `char` (`i8`) writes exactly one concrete byte. -/
theorem encodeInt_i8 (v : BitVec IntKind.i8.bits) :
    Mem.encodeInt .i8 v = [.byte (UInt8.ofBitVec v)] := by
  have h1 : IntKind.i8.bits / 8 = 1 := rfl
  simp only [Mem.encodeInt, IntKind.bytes, h1, List.range_one, List.map_cons, List.map_nil,
    Nat.mul_zero, Nat.shiftRight_zero, List.cons.injEq, MemByte.byte.injEq, and_true]
  apply UInt8.toBitVec_inj.mp
  have hlt : v.toNat < 256 := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hlt]
  rfl

theorem writeVal_i8 {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (ho : 0 ≤ off.toInt) (v : BitVec IntKind.i8.bits) :
    Sem.writeVal m b off (.int .i8) (.int .i8 v) = m.writeBytes b off [.byte (UInt8.ofBitVec v)] := by
  have h1 : IntKind.i8.align = 1 := rfl
  have hbv : BitVec.ofInt IntKind.i8.bits v.toInt = v := by
    apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (BitVec.le_toInt v) (@BitVec.toInt_lt IntKind.i8.bits v)
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?,
    h1, isAligned_one ho, valAsInt?, IntKind.signed, ↓reduceIte, hbv,
    bind, Option.bind]
  rw [encodeInt_i8]

theorem writeVal_i8_some {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hin : Mem.inBounds blk off 1 = true)
    (v : BitVec IntKind.i8.bits) :
    ∃ m', Sem.writeVal m b off (.int .i8) (.int .i8 v) = some m' ∧
      m.writeBytes b off [.byte (UInt8.ofBitVec v)] = some m' := by
  have ho : 0 ≤ off.toInt := (inBounds_iff.mp hin).1
  obtain ⟨m', hwb⟩ := writeBytes_eq_some hb hp (bs := [.byte (UInt8.ofBitVec v)]) hin
  exact ⟨m', (writeVal_i8 hb ho v).trans hwb, hwb⟩

/-- Same-block in-bounds pointer ordering (`<` / `<=` / `>` / `>=`). -/
theorem evalPtrCmp_same {m : Mem} {b : BlockId} {o1 o2 : Int64} {blk : Block}
    (op : BinOp) (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    (hb : m.blocks b = some blk)
    (ho1 : 0 ≤ o1.toInt ∧ o1.toInt ≤ blk.size)
    (ho2 : 0 ≤ o2.toInt ∧ o2.toInt ≤ blk.size) :
    Sem.evalPtrCmp m op (.ptr b o1) (.ptr b o2) =
      some (.int .i32 (if Sem.cmpOrd op o1.toInt o2.toInt then 1 else 0)) := by
  unfold Sem.evalPtrCmp
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp [hb, ho1.1, ho1.2, ho2.1, ho2.2]

end Rtmpdump.Proof
