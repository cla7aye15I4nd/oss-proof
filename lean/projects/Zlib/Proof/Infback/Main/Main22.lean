import Zlib.Proof.Infback.Main.Main21

/-!
# `Zlib.Proof.InfbackMain22` — helper facts for the prologue (statements 15..24)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_readVal_ptr_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty el : CTy} {v : Val}
    (hty : ty.unqual = .ptr el) (hr : Sem.readVal tags m b off ty = some v) :
    v = .null ∨ ∃ pb po, v = .ptr pb po := by
  unfold Sem.readVal at hr
  rw [hty] at hr
  cases hb : m.blocks b with
  | none => simp [hb, bind, Option.bind] at hr
  | some blk =>
    cases hal : Mem.isAligned blk off 8 <;> simp [hb, hal, guard, bind, Option.bind] at hr
    cases hrb : m.readBytes b off 8 <;> simp [hrb] at hr
    rename_i bs
    cases hd : Mem.decodePtr bs with
    | none => simp [hd] at hr
    | some d =>
      cases d <;> simp [hd] at hr
      · exact Or.inl hr.symm
      · exact Or.inr ⟨_, _, hr.symm⟩

theorem ib_readVal_int_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {k : IntKind}
    {v : Val} (hty : ty.unqual = .int k) (hr : Sem.readVal tags m b off ty = some v) :
    ∃ bv, v = .int k bv := by
  unfold Sem.readVal at hr
  rw [hty] at hr
  dsimp only [CTy.unqual, CTy.intKind?] at hr
  cases hb : m.blocks b with
  | none => simp [hb, bind, Option.bind] at hr
  | some blk =>
    rw [hb] at hr
    cases hal : Mem.isAligned blk off k.align
    · simp [hal, guard, bind, Option.bind] at hr
    · cases hrb : m.readBytes b off k.bytes with
      | none => simp [hal, hrb, guard, bind, Option.bind] at hr
      | some bs =>
        cases hdec : Mem.decodeInt k bs with
        | none => simp [hal, hrb, hdec, guard, bind, Option.bind] at hr
        | some w =>
          simp only [hal, hrb, hdec, guard, pure, ↓reduceIte, bind, Option.bind] at hr
          injection hr with hr'
          exact ⟨w, hr'.symm⟩

/-- `strm->msg = Z_NULL` write. -/
theorem ib_write_msg {ctx : IbCtx} {m : Mem} (h : IbSbSt ctx m) :
    ∃ m', Sem.writeVal m ctx.sb (ctx.sOff 48) (.ptr (.const_ (.int .i8))) .null = some m' ∧
      MemMutRange m m' ctx.sb (ctx.soff.toInt.toNat + 48) (ctx.soff.toInt.toNat + 56) := by
  rcases h.1 with ⟨_, _, sblk1, hinj1, hsb1, hsp1, _, _⟩; cases hinj1
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold sizeofTy sizeofAux; rfl
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  obtain ⟨hin48, hal48⟩ := ctx.sb_field_inBounds_aligned h.1 hsb1 (off := 48)
    (ty := .ptr (.const_ (.int .i8))) (by rw [hsz_p]; decide) (by rw [hal_p]; exact Nat.dvd_refl 8) (by rw [hal_p])
  obtain ⟨m2, hwr, _, hmut⟩ := writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
    (off := ctx.sOff 48) (ty := .ptr (.const_ (.int .i8))) (v := .null) hsb1 hsp1 hin48 hal48 rfl (Or.inl rfl)
  rw [ctx.sOff_toInt_toNat (by decide), hsz_p] at hmut
  exact ⟨m2, hwr, hmut⟩

/-- `readNatField?` of an inflate-state `u32` field, unchanged by a disjoint state write. -/
theorem ib_st_readNat_unch {ctx : IbCtx} {m m' : Mem} {lo hi : Nat} (h : IbSbSt ctx m)
    (hmut : MemMutRange m m' ctx.ibw.stBid lo hi) (fld : String) (off : Nat)
    (hfd : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩)
    (hb : off + 4 ≤ 808) (hd : off + 4 ≤ lo ∨ hi ≤ off) :
    readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
      readNatField? ctx.prog.tags m (.ptr ctx.ibw.stBid 0) "inflate_state" fld := by
  unfold readNatField?
  rw [readField?_inflate_state_eq hfd, readField?_inflate_state_eq hfd]
  dsimp only
  rw [state_readVal_disj h.2 hmut off (.int .u32) (by rw [sizeofTy_int]; exact hb)
    (by rw [sizeofTy_int]; exact hd)]

theorem ib_readNat_of_readVal_u32 {ctx : IbCtx} {m : Mem} (fld : String) (off : Nat)
    (hfd : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩) {n : Nat} (hn : n < 2 ^ 32)
    (hr : Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat off) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 n))) :
    readNatField? ctx.prog.tags m (.ptr ctx.ibw.stBid 0) "inflate_state" fld = some n := by
  unfold readNatField?
  rw [readField?_inflate_state_eq hfd]
  dsimp only
  rw [hr]
  simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
  dsimp only [IntKind.bits]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

end Zlib.Proof.Infback
