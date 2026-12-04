import Libpsl.Proof.Loader.BackEdge

namespace Libpsl.Proof.Loader

open C99 C99.Sem C99.Proof C99.Logic Machine Libpsl.Psl

def mergeCountStore : CExpr :=
  .assign .eq (.arrow (.var "v") "cur") (.binary .add (.var "n") (.lit 1))

theorem mergeCountStore_source :
    (match pslTU_fn_suffix_merge_duplicates.body with
     | .block [_, _, _, _, .expr e] => some e
     | _ => none) = some mergeCountStore := by rfl

private theorem vectorBounds (tags : TypeEnv) :
    sizeofTy tags Libpsl.Contract.vectorTy = 24 ∧ alignofTy tags Libpsl.Contract.vectorTy = 8 := by
  simp [Libpsl.Contract.vectorTy, sizeofTy, sizeofStructFields, alignofTy, alignofFields,
    CTy.bitWidth?, memberBit, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

set_option maxHeartbeats 1000000 in
/-- At loop exit the actual C assignment publishes the length of the retained prefix. -/
theorem MergePrefix.publishCount {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {h : MergeHeader p.tags m} {original : List MergeEntry} (a : MergePrefix p.tags m h original)
    (done' : a.todo = []) (limit : h.count ≤ 2^31 - 1) {iv : BitVec 32}
    (rep : iv.toInt = (a.n : Int))
    (vs : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy) Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (ns : LocalIntSlot env m "n" (.int .i32) .i32 iv) :
    ExprSpec p cfg ext Q env blks m os [] mergeCountStore (fun v ty after state mods =>
      v = .int .i32 (BitVec.ofNat 32 (a.n + 1)) ∧ ty = .int .i32 ∧ state = os ∧
      mods = [⟨h.vector, 20, 4⟩] ∧
      Libpsl.Contract.natField? p.tags after (.ptr h.vector 0) Libpsl.Contract.vectorTy "cur" =
        some (a.past ++ [a.last]).length ∧
      writeVal m h.vector 20 (.int .i32) v = some after) := by
  have span := a.cursor.span
  rw [done'] at span
  have ni := a.n_lt_it
  have bound : a.n < 2^31 - 1 := by simp at span; omega
  obtain ⟨blk, hb, _, perm, size, aligned⟩ := h.object
  rw [(vectorBounds _).1] at size
  rw [(vectorBounds _).2] at aligned
  have stop : Mem.inBounds blk 20 4 = true := inBounds_add size (k := 20) (by decide)
  have alignment : Mem.isAligned blk 20 4 = true := by
    have base := (isAligned_iff.mp aligned).2.2
    simp only [Int64.toInt_zero, Int.toNat_zero, Nat.add_zero] at base
    apply isAligned_iff.mpr
    refine ⟨by decide, by decide, ?_⟩
    change (blk.baseAddr.toNat + 20) % 4 = 0
    omega
  let newVal := BitVec.ofNat 32 (a.n + 1)
  obtain ⟨mem, stored⟩ := writeVal_int_some (ty := .int .i32) (k := .i32)
    (v := .int .i32 newVal) rfl rfl hb perm alignment stop rfl
  have read := readVal_writeVal_same_int p.tags hb stored
  have reprCount : newVal.toInt = (a.n + 1 : Nat) := by
    change (BitVec.ofInt 32 ((a.n + 1 : Nat) : Int)).toInt = _
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have countRead : Libpsl.Contract.natField? p.tags mem (.ptr h.vector 0) Libpsl.Contract.vectorTy "cur" =
      some (a.past ++ [a.last]).length := by
    simp [Libpsl.Contract.natField?, Libpsl.Contract.field?, vectorCurLayout, read, IntKind.signed]
    change 0 ≤ (newVal : BitVec 32).toInt ∧ (newVal : BitVec 32).toInt.toNat = a.past.length + 1
    rw [reprCount, a.n_eq]
    omega
  have lhs : PureLvalSpec p cfg ext Q env blks m os [] (.arrow (.var "v") "cur")
      (fun b off ty _ => b = h.vector ∧ off = 20 ∧ ty = .int .i32) := by
    apply LvalSpec.arrow (PureExprSpec.var_ptr vs (by intros; rfl)).to_expr
    rintro vp tp mem state mods ⟨⟨hv, ht⟩, hm, ho, hmods⟩
    subst vp tp mem state mods
    exact ⟨h.vector, 0, Libpsl.Contract.vectorTy, none, 20, .int .i32, _, rfl, rfl, rfl,
      vectorCurLayout _, selectionOrigin_scalar_field rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have rhs : PureExprSpec p cfg ext Q env blks m os [] (.binary .add (.var "n") (.lit 1))
      (fun v ty => v = .int .i32 newVal ∧ ty = .int .i32) :=
    PureExprSpec.binary_int (PureExprSpec.var_int ns (by intros; rfl))
      (PureExprSpec.lit p cfg ext Q env blks m os [] 1 .i32 .none .dec none) (addCursorOne rep bound)
  apply ExprSpec.assign_eq lhs.to_lval
  rintro b off lty _ m1 os1 mods1 ⟨⟨he, ho, ht⟩, hm, hs, hmd⟩
  subst b off lty m1 os1 mods1
  refine rhs.to_expr.mono ?_
  rintro v ty m1 os1 mods1 ⟨⟨he, ht⟩, hm, hs, hmd⟩
  subst v ty m1 os1 mods1
  exact ⟨rfl, _, mem, writePlace_scalar rfl (castVal_int_self_eq (k := .i32) rfl newVal) stored,
    rfl, rfl, rfl, by rw [sizeofTy_int]; rfl, countRead, stored⟩

end Libpsl.Proof.Loader
