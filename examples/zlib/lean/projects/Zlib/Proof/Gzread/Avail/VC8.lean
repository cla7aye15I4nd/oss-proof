import Zlib.Proof.Gzread.Avail.VC7

/-! # `gz_avail`: the byte-copy `do`-`while` loop against `gzAvailCopyInv` (`Zlib.Proof.GzreadAvailVC8`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAvail_regs_inj {A A' Q Q' : Nat} {b b' : BlockId} {n1 n2 q1 q2 p1 p2 : CTy} {r1 r2 : RegEnv}
    (hA : A < 2 ^ 32) (hA' : A' < 2 ^ 32) (hQ : Q < 2 ^ 63) (hQ' : Q' < 2 ^ 63)
    (h : ("n", Val.int .u32 (BitVec.ofNat IntKind.u32.bits A), n1) :: ("q", Val.ptr b (Int64.ofNat Q), q1) ::
        ("p", Val.ptr b (Int64.ofNat 0), p1) :: r1 =
      ("n", Val.int .u32 (BitVec.ofNat IntKind.u32.bits A'), n2) :: ("q", Val.ptr b' (Int64.ofNat Q'), q2) ::
        ("p", Val.ptr b' (Int64.ofNat 0), p2) :: r2) :
    A' = A ∧ Q' = Q ∧ b' = b ∧ n2 = n1 ∧ q2 = q1 ∧ p2 = p1 ∧ r2 = r1 := by
  simp only [List.cons.injEq, Prod.mk.injEq, Val.int.injEq, Val.ptr.injEq, true_and] at h
  obtain ⟨⟨hv, hn⟩, ⟨⟨hb, hq⟩, hqt⟩, ⟨_, hpt⟩, hr⟩ := h
  exact ⟨(gzAvail_bv32_ofNat_inj hA hA' (eq_of_heq hv)).symm, (gzr_int64_ofNat_inj_lt hQ hQ' hq).symm, hb.symm,
    hn.symm, hqt.symm, hpt.symm, hr.symm⟩

theorem gzAvail_memMut_step {m0 m1 m2 : Mem} {b : BlockId} {j : Nat}
    (h01 : MemMutRange m0 m1 b 0 j) (h12 : MemMutRange m1 m2 b j (j + 1)) : MemMutRange m0 m2 b 0 (j + 1) := by
  have w1 : MemMutRange m0 m1 b 0 (j + 1) := ⟨h01.1, h01.2.1, fun blk hb => by
    obtain ⟨blk', hb', hm, hk⟩ := h01.2.2 blk hb; exact ⟨blk', hb', hm, fun i hi => hk i (by omega)⟩⟩
  have w2 : MemMutRange m1 m2 b 0 (j + 1) := ⟨h12.1, h12.2.1, fun blk hb => by
    obtain ⟨blk', hb', hm, hk⟩ := h12.2.2 blk hb; exact ⟨blk', hb', hm, fun i hi => hk i (by omega)⟩⟩
  exact MemMutRange.trans w1 w2

theorem gzAvail_copy_meas {A : Nat} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {ty : CTy} (hA : A < 2 ^ 32) :
    gzAvailCopyMeas { regs := ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits A), ty) :: r, stack := stk, mem := m, os := os } = A := by
  simp only [gzAvailCopyMeas, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl, Nat.mod_eq_of_lt hA]

/-- Loop state after `j` copied bytes. -/
abbrev gzAvailCS (b : BlockId) (A Q j : Nat) (rest : RegEnv) (stk : Env) (m : Mem) (os : OSState) : SymState :=
  ⟨("n", .int .u32 (BitVec.ofNat IntKind.u32.bits (A - j)), .int .u32) ::
      ("q", .ptr b (Int64.ofNat (Q + j)), (CTy.int IntKind.u8).const_.ptr) ::
      ("p", .ptr b (Int64.ofNat j), (CTy.int IntKind.u8).ptr) :: rest, stk, m, os⟩

theorem gzAvail_copy_loop {strict : Bool} {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {k : ContPost} {b : BlockId} {A Q : Nat} {rest : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    (hcb : CursorBuf m b 0 0 A) (hA1 : 1 ≤ A) (hA : A < 2 ^ 32) (hro : ROByteBuf m b Q (Q + A)) (hQ : Q + A < 2 ^ 63)
    (hdone : ∀ m', CursorBuf m' b 0 A A → MemMutRange m m' b 0 A → ROByteBuf m' b Q (Q + A) →
      k.normal (gzAvailCS b A Q A rest stk m' os)) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy k (gzAvailCS b A Q 0 rest stk m os)
      (.doWhileLoop gzAvailCopyBody (.incDec .preDec (.var "n")) (gzAvailCopyInv strict) gzAvailCopyMeas) := by
  have hinit : gzAvailCopyCore (gzAvailCS b A Q 0 rest stk m os) (gzAvailCS b A Q 0 rest stk m os) :=
    ⟨b, A, Q, 0, _, _, _, rest, rfl, rfl, rfl, rfl, by omega, hA, hQ, hcb, MemMutRange.refl _ _ _ _, hro⟩
  rw [vcStmtGen_doWhileLoop_mk]
  refine ⟨?_, fun n s1 hs1 => ?_⟩
  · cases strict
    · exact ⟨hinit, fun h => nomatch h⟩
    · exact ⟨hinit, fun _ => rfl⟩
  have hcore : gzAvailCopyCore (gzAvailCS b A Q 0 rest stk m os) s1 ∧
      (strict = true → n = gzAvailCopyMeas s1) := by
    cases strict
    · exact ⟨hs1.2.1, fun h => nomatch h⟩
    · exact ⟨hs1.1, hs1.2⟩
  obtain ⟨⟨b', A', Q', j, nty, qty, pty, rest', h0, h1, hst, hos, hj, hA', hQ', hcb1, hmut1, hro1⟩, hn⟩ := hcore
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := gzAvail_regs_inj hA hA' (by omega) (by omega) h0
  subst A' Q' b' nty qty pty rest'
  rcases s1 with ⟨r1, st1, m1, os1⟩
  dsimp only at h1 hst hos hn hcb1 hmut1 hro1
  subst r1 st1 os1
  refine gzAvail_copy_iter hcb1 hj hA hro1 hQ (fun m' hj1 hcb' hmut' hro' => ?_) (fun m' hd hcb' hmut' hro' => ?_)
  · have hcore' : gzAvailCopyCore (gzAvailCS b A Q 0 rest stk m os) (gzAvailCS b A Q (j + 1) rest stk m' os) :=
      ⟨b, A, Q, j + 1, _, _, _, rest, rfl, rfl, rfl, rfl, hj1, hA, hQ, hcb', gzAvail_memMut_step hmut1 hmut', hro'⟩
    cases strict
    · exact ⟨hcore', fun h => nomatch h⟩
    · rw [gzAvail_copy_meas (by omega), hn rfl, gzAvail_copy_meas (by omega)]
      exact ⟨by omega, hcore', fun _ => by rw [gzAvail_copy_meas (by omega)]⟩
  · subst hd
    exact hdone m' hcb' (gzAvail_memMut_step hmut1 hmut') hro'

end Zlib.Proof
