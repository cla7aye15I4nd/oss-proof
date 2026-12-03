import Zlib.Proof.Infback.Modes.Len.Len9

/-!
# `Zlib.Proof.InfbackModesLen10` — `LEN` `[50]`: the root Huffman lookup `for (;;)` over
`state->lencode` (prefix bound `bits < here.bits + 8` at exit)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_m0_ne_stk {ctx : IbCtx} {m : Mem} {os : OSState} (hf : IbFrame ctx m os) {x b : BlockId}
    (hm0x : (ctx.m0.blocks x).isSome = true) (hne : x ≠ ctx.os0.errnoBlk) (hstk : b ∈ ctx.stkBlks) :
    x ≠ b := by
  intro heq; subst heq
  rcases Option.isSome_iff_exists.mp hm0x with ⟨gblk, hgblk⟩
  obtain ⟨_, hgkind⟩ := ctx.hInv0.2.2.1 x gblk hgblk hne
  have hmx : m.blocks x = some gblk := (hf.libOk.2.2.roGlobals x hm0x hne).trans hgblk
  obtain ⟨_, hsblk, hsk⟩ := hf.stk_kind _ hstk
  rw [hmx] at hsblk; cases hsblk; rw [hgkind] at hsk; cases hsk

/-- General-table prefix fact (cf. `PrefOK`). -/
def PrefOKG (ctx : IbCtx) (m : Mem) (tb : BlockId) (toff : Int64) (L bits hold : Nat) : Prop :=
  bits ≤ 7 ∨ ∀ r, r < 2 ^ L → r % 2 ^ (bits - 8) = (hold % 2 ^ L) % 2 ^ (bits - 8) →
    ∀ b8 : BitVec 8, Sem.readVal ctx.prog.tags m tb
      (Int64.ofInt (toff.toInt + 4 * (r : Int) + 1)) (.int .u8) = some (.int .u8 b8) → bits - 8 < b8.toNat

theorem PrefOKG.congr {ctx : IbCtx} {m m' : Mem} {tb : BlockId} {toff : Int64} {L bits hold : Nat}
    (h : PrefOKG ctx m tb toff L bits hold) (heq : m'.blocks tb = m.blocks tb) :
    PrefOKG ctx m' tb toff L bits hold := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr fun r hr hm b8 hrd => h r hr hm b8 ((readVal_eq_of_blocks_eq _ heq _ _).symm.trans hrd)

theorem PrefOKG.brk {ctx : IbCtx} {m : Mem} {tb : BlockId} {toff : Int64} {L bits hold : Nat}
    {b : BitVec 8} (h : PrefOKG ctx m tb toff L bits hold)
    (hrd : Sem.readVal ctx.prog.tags m tb
      (Int64.ofInt (toff.toInt + 4 * ((hold % 2 ^ L : Nat) : Int) + 1)) (.int .u8) = some (.int .u8 b))
    (hb1 : 1 ≤ b.toNat) : bits < b.toNat + 8 := by
  rcases h with h | h
  · omega
  · have := h _ (Nat.mod_lt _ (Nat.two_pow_pos _)) rfl b hrd
    omega

theorem PrefOKG.pull {ctx : IbCtx} {m : Mem} {tb : BlockId} {toff : Int64} {L bits hold byte : Nat}
    {cvb : BitVec 8}
    (hsub : SubtableBitsPrefix ctx.prog.tags m tb toff L)
    (hrd : Sem.readVal ctx.prog.tags m tb
      (Int64.ofInt (toff.toInt + 4 * ((hold % 2 ^ L : Nat) : Int) + 1)) (.int .u8) = some (.int .u8 cvb))
    (hgt : bits < cvb.toNat) :
    PrefOKG ctx m tb toff L (bits + 8) (hold + byte * 2 ^ bits) := by
  refine Or.inr fun r hr hmod b8 hrb => ?_
  simp only [Nat.add_sub_cancel] at hmod ⊢
  refine Classical.byContradiction fun hcon => ?_
  have hle : b8.toNat ≤ bits := by omega
  have hidx : hold % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmodc : ∀ c, c ≤ bits → (hold + byte * 2 ^ bits) % 2 ^ c = hold % 2 ^ c := fun c hc => by
    have e : 2 ^ bits = 2 ^ (bits - c) * 2 ^ c := by rw [← Nat.pow_add, Nat.sub_add_cancel hc]
    rw [e, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  have key : (hold % 2 ^ L) % 2 ^ b8.toNat = r % 2 ^ b8.toNat := by
    by_cases hbL : b8.toNat ≤ L
    · rw [Nat.mod_mod_of_dvd hold (Nat.pow_dvd_pow 2 hbL),
        ← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 hle), hmod,
        Nat.mod_mod_of_dvd ((hold + byte * 2 ^ bits) % 2 ^ L) (Nat.pow_dvd_pow 2 hle),
        Nat.mod_mod_of_dvd (hold + byte * 2 ^ bits) (Nat.pow_dvd_pow 2 hbL), hmodc _ hle]
    · have hLb : L ≤ bits := by omega
      have h1 : r % 2 ^ bits = r :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hLb))
      have h2 : (hold + byte * 2 ^ bits) % 2 ^ L % 2 ^ bits = (hold + byte * 2 ^ bits) % 2 ^ L :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by decide) hLb))
      rw [h1, h2, hmodc _ hLb] at hmod
      rw [hmod]
  have := hsub r hr (hold % 2 ^ L) hidx b8 cvb hrb hrd key
  omega

/-- `IbLenTables` across a step that only changes stack blocks (here / next). -/
theorem IbLenTables.of_stk_step {ctx : IbCtx} {m1 m2 : Mem} {os : OSState} {sf : IbFields}
    (hf : IbFrame ctx m1 os) (h : IbLenTables ctx m1 sf)
    (hpres : ∀ b, b ∉ ctx.stkBlks → IbPK ctx b → (m1.blocks b).isSome = true → m2.blocks b = m1.blocks b)
    (hibw2 : InflateBackInv ctx.prog.tags m2 (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hst : ctx.ibw.stBid ∉ ctx.stkBlks) (hstS : (m1.blocks ctx.ibw.stBid).isSome = true) :
    IbLenTables ctx m2 sf := by
  refine IbLenTables.of_non_st_eq (fun b hb hne => hpres b (fun hmem => ?_) (Or.inr (Or.inr (Or.inr (Or.inl hb)))) ?_)
    (hpres _ hst (Or.inr (Or.inl rfl)) hstS) hibw2 h
  · exact ib_m0_ne_stk hf hb hne hmem rfl
  · rcases Option.isSome_iff_exists.mp hb with ⟨gblk, hgblk⟩
    rw [(hf.libOk.2.2.roGlobals b hb hne).trans hgblk]; rfl

theorem IbLenTables.lencode_pk {ctx : IbCtx} {m : Mem} {sf : IbFields} {tb : BlockId} {toff : Int64}
    (hlt : IbLenTables ctx m sf) (hlc : sf.lencode = .ptr tb toff) : IbPK ctx tb := by
  rcases hlt.2.2.2.2.1 with ⟨_, _, _, hll, _⟩
  rw [hlc] at hll
  rcases hll with ⟨i, hp, _⟩ | ⟨b, hlu, hp, _⟩
  · injection hp with e1 _; subst e1; exact Or.inr (Or.inl rfl)
  · injection hp with e1 _; subst e1
    rcases ctx.h.lenfix_prop with ⟨b', blk_lf, hlu', hm0b, _⟩
    rw [hlu] at hlu'; cases hlu'
    exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hm0b]))))

theorem IbLenTables.distcode_pk {ctx : IbCtx} {m : Mem} {sf : IbFields} {tb : BlockId} {toff : Int64}
    (hlt : IbLenTables ctx m sf) (hlc : sf.distcode = .ptr tb toff) : IbPK ctx tb := by
  rcases hlt.2.2.2.2.2 with ⟨_, _, _, hll, _⟩
  rw [hlc] at hll
  rcases hll with ⟨i, hp, _⟩ | ⟨b, hlu, hp, _⟩
  · injection hp with e1 _; subst e1; exact Or.inr (Or.inl rfl)
  · injection hp with e1 _; subst e1
    rcases ctx.h.distfix_prop with ⟨b', blk_lf, hlu', hm0b, _⟩
    rw [hlu] at hlu'; cases hlu'
    exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hm0b]))))

def LenRootExit (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ IbLenTables ctx s.mem sf ∧
    sv.here = some cv ∧ 1 ≤ cv.bits.toNat ∧ cv.bits.toNat ≤ 15 ∧ cv.bits.toNat ≤ rv.bits ∧
    rv.bits < cv.bits.toNat + 8 ∧ (strict = true → infbackProgMeas s.os rv.have_ rv.bits < n) ∧
    (∃ used op bits val, PrefixCodeTable ctx.prog.tags s.mem sf.lencode sf.lenbits used false ∧
      cv = ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩ ∧
      op < 256 ∧ bits < 256 ∧ val < 65536 ∧
      CodeSlotEntryValid true false used sf.lenbits op bits val) ∧
    (∀ tb toff, sf.lencode = .ptr tb toff → cv.op.toNat &&& 16 = 0 → cv.op.toNat &&& 64 = 0 →
      cv.op.toNat ≠ 0 →
      SubtableBitsPrefix ctx.prog.tags s.mem tb (Int64.ofInt (toff.toInt + 4 * (cv.val.toNat : Int)))
        cv.op.toNat)

theorem CodeSlotEntryValid.link_count {isD : Bool} {count root op bits val : Nat}
    (h : CodeSlotEntryValid true isD count root op bits val)
    (h16 : op &&& 16 = 0) (h64 : op &&& 64 = 0) (h0 : op ≠ 0) :
    val + 2 ^ op ≤ count ∧ bits = root ∧ op + root ≤ 15 ∧ 2 ^ root ≤ val := by
  rcases h with ⟨_, _, _, hbody⟩
  simp only [h16, h64, ne_eq, not_true_eq_false, ↓reduceIte, h0, not_false_eq_true, and_self] at hbody
  obtain ⟨_, _, hb, hop, hpow, hc⟩ := hbody
  exact ⟨by rw [Nat.one_shiftLeft] at hc; exact hc, hb, hop, hpow⟩

def lenForInv (ctx : IbCtx) (strict : Bool) (n : Nat) (tb : BlockId) (toff : Int64)
    (_s0 : SymState) (n' : Nat) (s1 : SymState) : Prop :=
  ∃ rv sf sv, IbCore ctx strict rv sf sv s1 ∧ sf.mode = MODE_LEN ∧ IbLenTables ctx s1.mem sf ∧
    sf.lencode = .ptr tb toff ∧ rv.bits ≤ 22 ∧ PrefOKG ctx s1.mem tb toff sf.lenbits rv.bits rv.hold ∧
    (strict = true → infbackProgMeas s1.os rv.have_ rv.bits < n) ∧ (strict = true → n' = 30 - rv.bits)

def lenRootForA (ctx : IbCtx) (strict : Bool) (n : Nat) (tb : BlockId) (toff : Int64) : AnnStmt :=
  .forLoop none none none (.block [ibHereAssign, ibHereBreak, ibPullByteAnn])
    (lenForInv ctx strict n tb toff) ibForMeas

theorem ibSwitchList_len50 (ctx : IbCtx) (strict : Bool) (n : Nat) (tb : BlockId) (toff : Int64) :
    ibSwitchList.drop 50 = (lenRootForA ctx strict n tb toff).erase :: ibSwitchList.drop 51 := rfl

end Zlib.Proof.Infback
