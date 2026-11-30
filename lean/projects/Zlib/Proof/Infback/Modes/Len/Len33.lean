import Zlib.Proof.Infback.Modes.Len.Len32

/-!
# `Zlib.Proof.InfbackModesLen33` — helpers for the post-`inflate_fast` rebuild
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_readVal_int_kind {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {k : IntKind}
    (hty : ty.unqual = .int k) {v : Val} (h : Sem.readVal tags m b off ty = some v) :
    ∃ bv, v = .int k bv := by
  unfold Sem.readVal at h
  simp only [hty, CTy.unqual, CTy.intKind?, bind, Option.bind] at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb] at h
    cases hal : Mem.isAligned blk off k.align
    · simp [hal, guard] at h
    · cases hrb : m.readBytes b off k.bytes with
      | none => simp [hal, hrb, guard] at h
      | some bs =>
        cases hdec : Mem.decodeInt k bs with
        | none => simp [hal, hrb, hdec, guard] at h
        | some bv =>
          simp only [hal, hrb, hdec, guard, pure, ↓reduceIte, Option.some.injEq] at h
          exact ⟨bv, h.symm⟩

/-- `readNatField?` of an unsigned field back to the raw `readVal`. -/
theorem ib_readVal_of_readNat {tags : TypeEnv} {m : Mem} {p : Val} {tag fld : String} {b : BlockId}
    {off : Int64} {ty : CTy} {k : IntKind} {n : Nat}
    (hrf : readField? tags m p tag fld = Sem.readVal tags m b off ty) (hty : ty.unqual = .int k)
    (hsg : k.signed = false)
    (h : readNatField? tags m p tag fld = some n) :
    Sem.readVal tags m b off ty = some (.int k (BitVec.ofNat k.bits n)) := by
  unfold readNatField? at h
  rw [hrf] at h
  cases hr : Sem.readVal tags m b off ty with
  | none => simp [hr] at h
  | some v =>
    obtain ⟨bv, rfl⟩ := ib_readVal_int_kind hty hr
    simp only [hr, bind, Option.bind, hsg, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ib_readNat_of_readVal {tags : TypeEnv} {m : Mem} {p : Val} {tag fld : String} {b : BlockId}
    {off : Int64} {ty : CTy} {k : IntKind} {n : Nat}
    (hrf : readField? tags m p tag fld = Sem.readVal tags m b off ty)
    (hsg : k.signed = false) (hn : n < 2 ^ k.bits)
    (h : Sem.readVal tags m b off ty = some (.int k (BitVec.ofNat k.bits n))) :
    readNatField? tags m p tag fld = some n := by
  unfold readNatField?
  rw [hrf, h]
  simp only [bind, Option.bind, hsg, Bool.not_false, ↓reduceIte, Option.some.injEq]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Library globals (`m0` blocks other than `errno`) are none of `strm`, `state`, `window`, or the
stack cells. -/
theorem ib_m0_ne_core {ctx : IbCtx} {m : Mem} {os : OSState} (hf : IbFrame ctx m os) {x : BlockId}
    (hm0x : (ctx.m0.blocks x).isSome = true) (hne : x ≠ ctx.os0.errnoBlk) :
    x ≠ ctx.sb ∧ x ≠ ctx.ibw.stBid ∧ x ≠ ctx.ibw.winBid ∧ x ∉ ctx.stkBlks := by
  rcases Option.isSome_iff_exists.mp hm0x with ⟨gblk, hgblk⟩
  obtain ⟨hgperm, hgkind⟩ := ctx.hInv0.2.2.1 x gblk hgblk hne
  have hmx : m.blocks x = some gblk := (hf.libOk.2.2.roGlobals x hm0x hne).trans hgblk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, hsperm0, _⟩; cases hinj
    exact ctx.hInv0.m0_blocks_disjoint_of_writable hsb0 hsperm0 _ hm0x hne
  · intro heq; subst heq
    obtain ⟨_, hstb0, hstk0, _⟩ := ctx.hibw0.1
    obtain ⟨_, hstblk, _, _, _, hkind_eq, _⟩ := hf.st_meta _ hstb0
    rw [hmx] at hstblk; cases hstblk; rw [hgkind, hstk0] at hkind_eq; cases hkind_eq
  · intro heq; subst heq
    rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, hwperm0, _⟩; cases hinj
    obtain ⟨_, hwblk, _, _, hperm_eq, _⟩ := hf.win_meta _ hwb0
    rw [hmx] at hwblk; cases hwblk; rw [hgperm, hwperm0] at hperm_eq; cases hperm_eq
  · intro hstk
    obtain ⟨_, hsblk, hsk⟩ := hf.stk_kind _ hstk
    rw [hmx] at hsblk; cases hsblk; rw [hgkind] at hsk; cases hsk

end Zlib.Proof.Infback
