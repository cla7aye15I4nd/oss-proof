import C99.Proof.GlobalBindings

/-! Allocation metadata for the no-initializer path of global initialization. -/

namespace C99.Proof

open C99 Machine C99.Sem

/-- Every successful checked allocation leaves its fresh block present with the requested
allocation kind and permission. -/
theorem allocChecked_new_block {m m' : Mem} {sz al : Nat} {perm : Perm}
    {kind : AllocKind} {base : UInt64} {init : Nat → MemByte} {bid : BlockId}
    (halloc : allocChecked m sz al perm kind base init = some (bid, m')) :
    ∃ blk, m'.blocks bid = some blk ∧ blk.kind = kind ∧ blk.perm = perm := by
  unfold allocChecked at halloc
  split at halloc
  · next hsz =>
    split at halloc
    · next hal =>
      split at halloc
      · next hbase =>
        simp only [Option.some.injEq] at halloc
        rcases halloc with ⟨rfl, rfl⟩
        have hblk := alloc_blocks_eq m sz al perm kind base init hsz hal hbase
        refine ⟨⟨sz, al, perm, kind, base, init, hsz, hal, hbase⟩, ?_, rfl, rfl⟩
        simp [Mem.alloc] at hblk ⊢
      · cases halloc
    · cases halloc
  · cases halloc

/-- A successful no-initializer `allocVarInit` leaves its fresh global allocation
present in the result, with readonly permission when the resolved type is const. -/
theorem allocVarInit_noInit_block {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {d : VarDecl}
    {bid : BlockId} {ty : CTy} (hno : d.init? = none)
    (hinit : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧
      (blk.perm = .ro ↔ (resolveDeclTy d.ty none).isReadOnly = true) := by
  unfold allocVarInit at hinit
  simp only [hno, bind, Option.bind, pure, Pure.pure] at hinit
  cases ha : allocChecked m (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)))
      (max 1 (alignofTy prog.tags (resolveDeclTy d.ty none))) .rw .global (base idx)
      (fun _ => .byte 0) with
  | none => simp [ha] at hinit
  | some pair =>
      rcases pair with ⟨bid0, m1⟩
      simp only [ha] at hinit
      simp only [Option.some.injEq, Prod.mk.injEq] at hinit
      rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
      have ha' : allocChecked m (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)))
          (max 1 (alignofTy prog.tags (resolveDeclTy d.ty none))) .rw .global (base idx)
          (fun _ => .byte 0) = some (bid0, m1) := ha
      have hsz : max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)) < ptrDiffLimit := by
        unfold allocChecked at ha'
        split at ha' <;> try contradiction
        assumption
      have hal : 0 < max 1 (alignofTy prog.tags (resolveDeclTy d.ty none)) := by omega
      have hbase : (base idx).toNat % max 1 (alignofTy prog.tags (resolveDeclTy d.ty none)) = 0 := by
        by_cases hb : (base idx).toNat % max 1 (alignofTy prog.tags (resolveDeclTy d.ty none)) = 0
        · exact hb
        · have hnone : allocChecked m (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)))
              (max 1 (alignofTy prog.tags (resolveDeclTy d.ty none))) .rw .global (base idx)
              (fun _ => .byte 0) = none := by
            simp [allocChecked, hsz, hal, hb]
          rw [hnone] at ha
          contradiction
      have halloc : m.alloc (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)))
          (max 1 (alignofTy prog.tags (resolveDeclTy d.ty none))) .rw .global (base idx)
          (fun _ => .byte 0) hsz hal hbase = (bid0, m1) := by
        simpa [allocChecked, hsz, hal, hbase] using ha
      have hbid : bid0 = m.nextBlock := by
        exact allocChecked_bid_eq_nextBlock ha'
      have hblk := alloc_blocks_eq m
        (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)))
        (max 1 (alignofTy prog.tags (resolveDeclTy d.ty none))) .rw .global (base idx)
        (fun _ => .byte 0) hsz hal hbase
      let blk : Block := ⟨max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)),
        max 1 (alignofTy prog.tags (resolveDeclTy d.ty none)), .rw, .global,
        base idx, (fun _ => .byte 0), hsz, hal, hbase⟩
      have hmem : m1.blocks bid0 = some blk := by
        rw [hbid]
        simpa [halloc, blk] using hblk
      by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true
      · refine ⟨{ blk with perm := .ro }, ?_, rfl, ?_⟩
        · simp [hro, hmem, blk]
        · simp [hro]
      · refine ⟨blk, ?_, rfl, ?_⟩
        · simp [hro, hmem, blk]
        · simp [hro]

end C99.Proof
