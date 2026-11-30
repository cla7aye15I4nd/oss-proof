import Zlib.Proof.Infback.Main.Main21

/-!
# `Zlib.Proof.InfbackMain22` — helper facts for the prologue (statements 15..24)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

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
    ∃ m', Sem.writeVal m ctx.sb 48 (.ptr (.const_ (.int .i8))) .null = some m' ∧
      MemMutRange m m' ctx.sb 48 56 := by
  rcases h.1 with ⟨_, _, sblk1, hinj1, hsb1, hsp1, hsin1, hsal1⟩; cases hinj1
  have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hal_z : alignofTy ctx.prog.tags (.structTy "z_stream_s") = 8 :=
    (zStreamLayoutOK_of_init ctx.h).alignEq
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold sizeofTy sizeofAux; rfl
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  have hin48 : Mem.inBounds sblk1 48 (sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    have hbnd := inBounds_iff.mp hsin1
    rw [hsz_z] at hbnd
    have h48tn : (48 : Int64).toInt.toNat = 48 := rfl
    rw [inBounds_iff, h48tn, hsz_p]; refine ⟨by decide, by omega⟩
  have hal48 : Mem.isAligned sblk1 48 (alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [hal_z] at hsal1; rw [hal_p]
    unfold Mem.isAligned at hsal1 ⊢
    have h0 : (0 : Int64).toInt = 0 := rfl
    have h48i : (48 : Int64).toInt = 48 := rfl
    rw [h0] at hsal1; rw [h48i]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsal1 ⊢
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  obtain ⟨m2, hwr, _, hmut⟩ := writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
    (ty := .ptr (.const_ (.int .i8))) (v := .null) hsb1 hsp1 hin48 hal48 rfl (Or.inl rfl)
  refine ⟨m2, hwr, ?_⟩
  rw [hsz_p] at hmut
  exact hmut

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
