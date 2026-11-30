import Zlib.Proof.Inflate.Main.Tail

/-!
# `Zlib.Proof.InflateMainPostRet` — `hpost` conjuncts: return codes and stream buffers

Per-conjunct lemmas for the final `IfCallPostG` at `return ret;` (statement 34):
* `ifp_ret_clauses`: the progress clause `r = Z_OK → progress`, the `flush = Z_NO_FLUSH` return
  set, the HEAD clause, and the range of the returned code (from `IfRetOk`, the HEAD leave fact,
  and `vc_leave_ret`'s `Z_BUF_ERROR` rewrite);
* `ifp_in_clauses`: the `next_in` / `avail_in` relations (from `IfInBuf` at the exit memory);
* `ifp_out_clauses`: the `next_out` / `avail_out` relations (from `IfOutBuf` and the frame's
  `out_range`).
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifp_bv32_ne {a : BitVec 32} {x y : Int} (h : a.toInt = x) (hne : x ≠ y) :
    a.toInt ≠ y := by rw [h]; exact hne

/-- Return-code clauses of the post (`availIn' = have`, `availOut' = left` after `RESTORE()`). -/
theorem ifp_ret_clauses {ctx : IfCtx} {rv : IfRegs} {r r' : BitVec 32}
    (hok : IfRetOk ctx rv) (hrv : rv.ret = .int .i32 r) (hin : rv.in_ = ctx.availIn0)
    (hlo : rv.left ≤ rv.out) (hout : rv.out ≤ ctx.availOut0)
    (hhd : r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ < ctx.availIn0)
    (h1 : IfBufErr ctx (tailRegs rv) r → r'.toInt = -5)
    (h2 : ¬ IfBufErr ctx (tailRegs rv) r → r' = r) :
    (r'.toInt = 0 → rv.have_ < ctx.availIn0 ∨ rv.left < ctx.availOut0) ∧
    (ctx.flush.toInt = 0 → ctx.availIn0 > 0 → ctx.availOut0 > 0 →
      r'.toInt = 0 ∨ r'.toInt = 1 ∨ r'.toInt = 2 ∨ r'.toInt = -2 ∨ r'.toInt = -3 ∨
        r'.toInt = -4) ∧
    (ctx.mode0 = M_HEAD → ctx.bits0 = 0 → r'.toInt = 1 → rv.have_ < ctx.availIn0) ∧
    (r'.toInt = 0 ∨ r'.toInt = 1 ∨ r'.toInt = -3 ∨ r'.toInt = -5) := by
  obtain ⟨r0, hr0, hz, hrange⟩ := hok
  rw [hrv] at hr0; cases hr0
  have htin : (tailRegs rv).in_ = rv.in_ - rv.have_ := rfl
  have htout : (tailRegs rv).out = rv.out - rv.left := rfl
  by_cases hb : IfBufErr ctx (tailRegs rv) r
  · have hr' := h1 hb
    obtain ⟨hcond, hr00⟩ := hb
    rw [htin, htout] at hcond
    refine ⟨fun h => absurd (h.symm.trans hr') (by decide), fun hf hai hao => ?_,
      fun _ _ h => absurd (h.symm.trans hr') (by decide), Or.inr (Or.inr (Or.inr hr'))⟩
    exfalso
    rcases hz hr00 with h0 | ⟨hl0, hoeq⟩ | h5 | h6
    · rcases hcond with ⟨hc1, _⟩ | h4
      · omega
      · rw [hf] at h4; exact absurd h4 (by decide)
    · rcases hcond with ⟨_, hc2⟩ | h4
      · omega
      · rw [hf] at h4; exact absurd h4 (by decide)
    · rw [hf] at h5; exact absurd h5 (by decide)
    · rw [hf] at h6; exact absurd h6 (by decide)
  · have hr' := h2 hb
    subst hr'
    refine ⟨fun h0 => ?_, fun _ _ _ => ?_, fun hm hb0 h1' => hhd h1' hm hb0, ?_⟩
    · have hnb : ¬ ((rv.in_ - rv.have_ = 0 ∧ rv.out - rv.left = 0) ∨ ctx.flush.toInt = 4) :=
        fun hc => hb ⟨by rw [htin, htout]; exact hc, h0⟩
      omega
    · rcases hrange with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rcases hrange with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))

/-- `next_in` / `avail_in` clauses of the post from `IfInBuf` at the exit memory. -/
theorem ifp_in_clauses {ctx : IfCtx} {m' : Mem} {have_ : Nat} {next : Val}
    (hib : IfInBuf ctx m' have_ next) :
    have_ ≤ ctx.availIn0 ∧ (have_ = ctx.availIn0 → next = ctx.nextIn0) ∧
    (have_ < ctx.availIn0 → ∃ ib ioff, ctx.nextIn0 = .ptr ib ioff ∧
      next = .ptr ib (Int64.ofInt (ioff.toInt + (ctx.availIn0 - have_))) ∧
      (have_ = 0 ∨ Readable m' next have_)) := by
  obtain ⟨hle, hrd, hor⟩ := hib
  refine ⟨hle, fun heq => ?_, fun hlt => ?_⟩
  · rcases hor with ⟨_, h⟩ | ⟨ib, io, h0, _, _, h⟩
    · exact h
    · rw [h, h0, heq, Nat.sub_self]
      rw [show io.toInt + ((0 : Nat) : Int) = io.toInt by omega, int64_ofInt_toInt_self]
  · rcases hor with ⟨h, _⟩ | ⟨ib, io, h0, _, _, h⟩
    · omega
    · refine ⟨ib, io, h0, ?_, hrd⟩
      rw [h]; congr 2; omega

private theorem ifp_writable_adv {m : Mem} {b : BlockId} {off : Int64} {len k : Nat}
    (hw : Writable m (.ptr b off) len) (hk : k ≤ len) :
    Writable m (.ptr b (Int64.ofInt (off.toInt + k))) (len - k) := by
  rcases hw with ⟨_, _, blk, hp, hb, hperm, hin⟩; cases hp
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff' : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k :=
    int64_ofInt_toInt (by omega) (by omega)
  exact ⟨b, _, blk, rfl, hb, hperm, inBounds_iff.mpr ⟨by rw [hoff']; omega, by rw [hoff']; omega⟩⟩

/-- `next_out` / `avail_out` clauses of the post from `IfOutBuf` and the frame. -/
theorem ifp_out_clauses {ctx : IfCtx} {m' : Mem} {os' : OSState} {left : Nat} {put : Val}
    (hob : IfOutBuf ctx m' left put) (hf : IfFrame ctx m' os') :
    left ≤ ctx.availOut0 ∧ (left = ctx.availOut0 → put = ctx.nextOut0) ∧
    (left < ctx.availOut0 → ∃ ob ooff, ctx.nextOut0 = .ptr ob ooff ∧
      put = .ptr ob (Int64.ofInt (ooff.toInt + (ctx.availOut0 - left))) ∧
      Readable m' ctx.nextOut0 (ctx.availOut0 - left) ∧
      PreservesOutsideRange ctx.mIn m' ob ooff ctx.availOut0 ∧
      (left = 0 ∨ Writable m' put left)) := by
  obtain ⟨hle, hor, hw, hrd⟩ := hob
  refine ⟨hle, fun heq => ?_, fun hlt => ?_⟩
  · rcases hor with ⟨_, h⟩ | ⟨ob, oo, h0, h⟩
    · exact h
    · rw [h, h0, heq, Nat.sub_self]
      rw [show oo.toInt + ((0 : Nat) : Int) = oo.toInt by omega, int64_ofInt_toInt_self]
  · have hpos : 0 < ctx.availOut0 := by omega
    have hw' : Writable m' ctx.nextOut0 ctx.availOut0 := hw.resolve_left (by omega)
    have hrd' : Readable m' ctx.nextOut0 (ctx.availOut0 - left) := hrd.resolve_left (by omega)
    rcases hor with ⟨h, _⟩ | ⟨ob, oo, h0, h⟩
    · omega
    · refine ⟨ob, oo, h0, ?_, hrd', hf.out_range ob oo hpos h0, Or.inr ?_⟩
      · rw [h]; congr 2; omega
      · rw [h0] at hw'
        have := ifp_writable_adv hw' (Nat.sub_le ctx.availOut0 left)
        rw [show ctx.availOut0 - (ctx.availOut0 - left) = left by omega] at this
        rw [h]; exact this

end Zlib.Proof.InflateMain

namespace Zlib.Proof.InflateMain

open C99 Machine

/-- `strm->data_type = (int)state->bits + (last ? 64 : 0) + (mode == TYPE ? 128 : 0) +
(mode == LEN_ || mode == COPY_ ? 256 : 0)` (statement 32): with `bits ≤ 39` every partial sum is
in `int` range, so each signed `+` is defined (`ofIntExact .i32` succeeds). -/
theorem ifp_dataType_range {a b c d : Int} (ha : 0 ≤ a ∧ a ≤ 39) (hb : b = 0 ∨ b = 64)
    (hc : c = 0 ∨ c = 128) (hd : d = 0 ∨ d = 256) :
    IntKind.i32.inRange (a + b) = true ∧ IntKind.i32.inRange (a + b + c) = true ∧
      IntKind.i32.inRange (a + b + c + d) = true ∧ 0 ≤ a + b + c + d ∧ a + b + c + d ≤ 487 := by
  have e1 : IntKind.i32.minVal = -2147483648 := rfl
  have e2 : IntKind.i32.maxVal = 2147483647 := rfl
  simp only [IntKind.inRange, e1, e2, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- The `(int)state->bits` cast: the value is unchanged (`bits ≤ 39`). -/
theorem ifp_bits_cast {bits : BitVec 32} (hb : bits.toNat ≤ 39) :
    (BitVec.ofInt 32 (bits.toNat : Int)).toInt = (bits.toNat : Int) := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

end Zlib.Proof.InflateMain
