import Libpsl.Proof.Loader.EntryRead
import SepLogic.Hoare

/-! WPTerm proof of the nonduplicate source store in `suffix_merge_duplicates`. -/

namespace Libpsl.Proof.Loader

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic

/-- Generic signed-i32 preincrement: a mathematical value in range increments without C overflow. -/
theorem i32PreIncEval {old : BitVec 32} {n : Nat}
    (hrep : old.toInt = (n : Int)) (hhi : (n : Int) + 1 < 2 ^ 31) :
    ∃ new : BitVec 32,
      Sem.evalIntBinary .add (.int .i32 old)
        (.int .i32 (BitVec.ofInt 32 (1 : Int))) = some (.int .i32 new, .int .i32) ∧
      new.toInt = (n + 1 : Nat) := by
  let one : BitVec 32 := BitVec.ofInt 32 (1 : Int)
  have hone : one.toInt = 1 := by
    dsimp [one]
  have hadd := evalIntBinary_add_i32 old one (by omega) (by rw [hrep, hone]; exact hhi)
  refine ⟨old + one, ?_, ?_⟩
  · simpa [one] using hadd
  · have hno : ¬ BitVec.saddOverflow old one := by
      simp [BitVec.saddOverflow, hrep, hone]
      omega
    rw [BitVec.toInt_add_of_not_saddOverflow hno]
    simp [hrep, hone]

/-- A well-formed destination slot accepts the retained entry pointer and reads it back. -/
theorem suffixKeep_pointerWrite
    {tags : TypeEnv} {m : Mem} {storage object : BlockId} {i : Nat} {blk : Block}
    (hblk : m.blocks storage = some blk)
    (hrw : blk.perm = .rw)
    (hal : Mem.isAligned blk (vectorSlotOffset tags i) 8 = true)
    (hin : Mem.inBounds blk (vectorSlotOffset tags i) 8 = true) :
    ∃ m', Sem.writeVal m storage (vectorSlotOffset tags i)
        Libpsl.Contract.entryPtrTy (.ptr object 0) = some m' ∧
      Libpsl.Contract.vectorSlot? tags m' (.ptr storage 0) i = some (.ptr object 0) := by
  have hwrite := C99.Proof.writeVal_ptr_some (m := m) (b := storage)
    (off := vectorSlotOffset tags i) (blk := blk) (ty := Libpsl.Contract.entryPtrTy)
    (el := Libpsl.Contract.entryTy) (v := .ptr object 0)
    (by simp [Libpsl.Contract.entryPtrTy, CTy.isConst]) (by rfl) hblk hrw hal hin
    (Or.inr ⟨object, 0, rfl⟩)
  rcases hwrite with ⟨m', hw⟩
  exact ⟨m', hw, vectorSlot_write_here hblk hw⟩

def suffixKeepDestinationPost {tags : TypeEnv} {m : Mem}
    (env : Env) (h : MergeHeader tags m) (n : Nat) (new : BitVec 32) (os : OSState) :
    BlockId → Int64 → CTy → Option PtrOrigin → Mem → OSState → ModSet → Prop :=
  fun b off ty _ m' os' mods' =>
    b = h.storage ∧ off = vectorSlotOffset tags (n + 1) ∧ ty = Libpsl.Contract.entryPtrTy ∧
    ∃ nb, env.lookup "n" = some (nb, .int .i32) ∧
      LocalIntSlot env m' "n" (.int .i32) .i32 new ∧
      FrameMod m m' (· = nb) ∧ os' = os ∧ mods' = [⟨nb, 0, 4⟩]

/-- The verified entry read, lifted to a nonempty active modification set. The explicit
conflict premises ensure those writes are disjoint from the vector header, local slots,
and source array slot. -/
theorem MergeHeader.entryReadExprAt {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {mods : ModSet} (h : MergeHeader p.tags m) {index : String} {i : Nat}
    {iv : BitVec 32} {out : Val}
    (vslot : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy)
      Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (islot : LocalIntSlot env m index (.int .i32) .i32 iv)
    (rep : iv.toInt = (i : Int)) (bounded : i < h.capacity)
    (stored : Libpsl.Contract.vectorSlot? p.tags m (.ptr h.storage 0) i = some out)
    (vmod : ∀ b, env.lookup "v" = some (b, .ptr Libpsl.Contract.vectorTy) →
      mods.conflicts b 0 8 = false)
    (imod : ∀ b, env.lookup index = some (b, .int .i32) →
      mods.conflicts b 0 4 = false)
    (headMod : mods.conflicts h.vector
      (Int64.ofInt (Int64.toInt 0 + 8)) (sizeofTy p.tags (.ptr Libpsl.Contract.entryPtrTy)) = false)
    (slotMod : mods.conflicts h.storage (vectorSlotOffset p.tags i) 8 = false) :
    PureExprSpec p cfg ext Q env blks m os mods
      (.index (.arrow (.var "v") "entry") (.var index))
      (fun v ty => v = out ∧ ty = Libpsl.Contract.entryPtrTy.decay) := by
  have base : PureExprSpec p cfg ext Q env blks m os mods
      (.arrow (.var "v") "entry")
      (fun v ty => v = .ptr h.storage 0 ∧ ty = (CTy.ptr Libpsl.Contract.entryPtrTy).decay) := by
    refine ExprSpec.arrow (PureExprSpec.var_ptr vslot vmod).to_expr ?_
    rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
    subst vp tp m1 os1 mods1
    have rd : readVal p.tags m h.vector 8 (.ptr Libpsl.Contract.entryPtrTy) =
        some (.ptr h.storage 0) := by
      simpa [Libpsl.Contract.field?, vectorEntryFieldLayout] using h.entryField
    exact ⟨h.vector, 0, Libpsl.Contract.vectorTy, none, 8, .ptr Libpsl.Contract.entryPtrTy,
      .ptr h.storage 0, _, rfl, rfl, rfl, vectorEntryFieldLayout _,
      readSelection_scalar rfl headMod rd, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨blk, hb, _, _, arrayBounds⟩ := h.array
  have span := (inBounds_iff.mp arrayBounds).2
  have width : sizeofTy p.tags Libpsl.Contract.entryPtrTy = 8 := by
    simp [Libpsl.Contract.entryPtrTy]
  simp only [width, Int64.toInt_zero, Int.toNat_zero, Nat.zero_add] at span
  have limit := blk.sizeLt
  have hslot : mods.conflicts h.storage (vectorSlotOffset p.tags i)
      (sizeofTy p.tags Libpsl.Contract.entryPtrTy) = false := by
    simpa [width] using slotMod
  have hbound := vslot.subscriptBound_arrow_ptr (protos := p.fnProtos)
    (Libpsl.Proof.Loader.vectorEntryFieldLayout p.tags)
  refine ExprSpec.index base.to_expr ?_
  rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
  subst vp tp m1 os1 mods1
  refine (PureExprSpec.var_int (prog := p) (cfg := cfg) (ext := ext) (Q := Q)
    (blks := blks) (mods := mods) islot imod).to_expr.mono ?_
  rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
  subst vp tp m1 os1 mods1
  exact ⟨Libpsl.Contract.entryPtrTy, .i32, iv.toInt, h.storage,
    vectorSlotOffset p.tags i, none, out, _, rfl, rfl,
    (by rw [hbound]; exact evalPtrAdd_vectorSlot hb rep (by omega) (by omega)),
    readSelection_scalar rfl hslot (vectorSlot_readVal stored),
    ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Evaluate the actual destination lvalue `v->entry[++n]`. The result carries the local
preincrement write and frame so the RHS read can be proved in the postincrement state. -/
theorem suffixMergeKeepDestinationLval
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {h : MergeHeader p.tags m}
    {old new : BitVec 32} {n : Nat}
    (vslot : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy)
      Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (nslot : LocalIntSlot env m "n" (.int .i32) .i32 old)
    (hnc : ∀ b, env.lookup "n" = some (b, .int .i32) →
      ModSet.conflicts [] b 0 4 = false)
    (hadd : Sem.evalIntBinary .add (.int .i32 old)
      (.int .i32 (BitVec.ofInt 32 1)) = some (.int .i32 new, .int .i32))
    (newRep : new.toInt = (n + 1 : Nat))
    (nNotVector : ∀ b, env.lookup "n" = some (b, .int .i32) → b ≠ h.vector)
    (nNotStorage : ∀ b, env.lookup "n" = some (b, .int .i32) → b ≠ h.storage)
    (destBounds : ∃ blk, m.blocks h.storage = some blk ∧ (n + 2) * 8 ≤ blk.size) :
    LvalSpec p cfg ext Q env blks m os []
      (.index (.arrow (.var "v") "entry") (.incDec .preInc (.var "n")))
      (suffixKeepDestinationPost env h n new os) := by
  have base : ExprSpec p cfg ext Q env blks m os [] (.arrow (.var "v") "entry")
      (fun v ty m' os' mods' => v = .ptr h.storage 0 ∧
        ty = (CTy.ptr Libpsl.Contract.entryPtrTy).decay ∧ m' = m ∧ os' = os ∧ mods' = []) := by
    refine ExprSpec.arrow (PureExprSpec.var_ptr vslot (by intros; rfl)).to_expr ?_
    rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
    subst vp tp m1 os1 mods1
    have rd : readVal p.tags m h.vector 8 (.ptr Libpsl.Contract.entryPtrTy) =
        some (.ptr h.storage 0) := by
      simpa [Libpsl.Contract.field?, vectorEntryFieldLayout] using h.entryField
    exact ⟨h.vector, 0, Libpsl.Contract.vectorTy, none, 8, .ptr Libpsl.Contract.entryPtrTy,
      .ptr h.storage 0, .ptr Libpsl.Contract.entryPtrTy, rfl, rfl, rfl,
      vectorEntryFieldLayout _, readSelection_scalar rfl rfl rd,
      ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have hbound := vslot.subscriptBound_arrow_ptr (protos := p.fnProtos)
    (Libpsl.Proof.Loader.vectorEntryFieldLayout p.tags)
  apply LvalSpec.index base ?_
  intro vp tp m1 os1 mods1 hp
  rcases hp with ⟨hv, ht, hm, hos, hmods⟩
  cases hv
  cases ht
  subst m1
  subst os1
  subst mods1
  have inc := ExprSpec.incDec_int_slot (prog := p) (cfg := cfg) (ext := ext)
    (Q := Q) (env := env) (blks := blks) (m := m) (os := os) (mods := [])
    (op := .preInc) (x := "n") (ty := .int .i32) (k := .i32) (old := old)
    rfl nslot (by simpa [IntKind.bytes, IntKind.bits] using hnc) hadd
  refine inc.mono ?_
  intro rv rt m' os' mods' hpost
  rcases hpost with ⟨nb, hlookup, rfl, rfl, nslot', hfr, hos, hmods⟩
  have hmods4 : mods' = [⟨nb, 0, 4⟩] := by
    simpa [IntKind.bytes, IntKind.bits] using hmods
  have hvec : m'.blocks h.vector = m.blocks h.vector := by
    have ⟨blk, hb, _, _, _, _⟩ := h.object
    rw [hfr.blocks_some_of_notin hb (Ne.symm (nNotVector nb hlookup)), hb]
  have hstorage : m'.blocks h.storage = m.blocks h.storage := by
    obtain ⟨blk, hb, _, _, _⟩ := h.array
    rw [hfr.blocks_some_of_notin hb (Ne.symm (nNotStorage nb hlookup)), hb]
  have hmhead := h.of_blocks_eq hvec hstorage
  obtain ⟨blk, hblk, _, _, _⟩ := hmhead.array
  obtain ⟨blk0, hblk0, hsize⟩ := destBounds
  have hblkEq : m'.blocks h.storage = some blk0 := by rw [hstorage, hblk0]
  have hlimit : blk0.size < ptrDiffLimit := blk0.sizeLt
  have hptr := evalPtrAdd_vectorSlot (cfg := cfg) (tags := p.tags)
    hblkEq newRep (by omega) (by omega)
  refine ⟨Libpsl.Contract.entryPtrTy, .i32, new.toInt, h.storage,
    vectorSlotOffset p.tags (n + 1), none, ?_, ?_, (by rw [hbound]; exact hptr), rfl, ?_⟩
  · rfl
  · rfl
  · exact ⟨rfl, rfl, rfl, ⟨nb, hlookup, nslot', hfr, hos, hmods4⟩⟩

/-- The RHS source subscript remains readable after `++n`. Its proof uses the actual loop
source slot plus the frame produced by `suffixMergeKeepDestinationLval`. -/
theorem suffixMergeKeepRhsAfterIncrement
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {h : MergeHeader p.tags m} {n it : Nat}
    {new iv : BitVec 32} {object : BlockId}
    (vslot : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy)
      Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (itslot : LocalIntSlot env m "it" (.int .i32) .i32 iv)
    (itRep : iv.toInt = (it : Int))
    (sourceSlot : Libpsl.Contract.vectorSlot? p.tags m (.ptr h.storage 0) it =
      some (.ptr object 0))
    (_itI32 : it < 2 ^ 31)
    (itBound : it < h.capacity)
    (nNotVector : ∀ nb, env.lookup "n" = some (nb, .int .i32) → nb ≠ h.vector)
    (nNotStorage : ∀ nb, env.lookup "n" = some (nb, .int .i32) → nb ≠ h.storage)
    (nNotV : ∀ nb vb, env.lookup "n" = some (nb, .int .i32) →
      env.lookup "v" = some (vb, .ptr Libpsl.Contract.vectorTy) → nb ≠ vb)
    (nNotIt : ∀ nb ib, env.lookup "n" = some (nb, .int .i32) →
      env.lookup "it" = some (ib, .int .i32) → nb ≠ ib) :
    ∀ m' os' mods' b off ty origin,
      suffixKeepDestinationPost env h n new os b off ty origin m' os' mods' →
      PureExprSpec p cfg ext Q env blks m' os' mods'
        (.index (.arrow (.var "v") "entry") (.var "it"))
        (fun v rty => v = .ptr object 0 ∧ rty = Libpsl.Contract.entryPtrTy.decay) := by
  intro m' os' mods' b off ty _ hd
  rcases hd with ⟨hb, hoff, hty, nb, hlookup, nslot', hfr, hos, hmods⟩
  subst b off ty
  subst os'
  have hvec : m'.blocks h.vector = m.blocks h.vector := by
    obtain ⟨blk, hb, _, _, _, _⟩ := h.object
    rw [hfr.blocks_some_of_notin hb (fun heq => nNotVector nb hlookup (by simp [heq])), hb]
  have hstorage : m'.blocks h.storage = m.blocks h.storage := by
    obtain ⟨blk, hb, _, _, _⟩ := h.array
    rw [hfr.blocks_some_of_notin hb (fun heq => nNotStorage nb hlookup (by simp [heq])), hb]
  let h' := h.of_blocks_eq hvec hstorage
  have vslot' : LocalPtrSlot env m' "v" (.ptr Libpsl.Contract.vectorTy)
      Libpsl.Contract.vectorTy (.ptr h'.vector 0) := by
    have hv := vslot.preserve_frameMod hfr (by
      intro vb vblk hlookupV hvblk hallowed
      exact (nNotV nb vb hlookup hlookupV) hallowed.symm)
    change LocalPtrSlot env m' "v" (.ptr Libpsl.Contract.vectorTy)
      Libpsl.Contract.vectorTy (.ptr h.vector 0)
    exact hv
  have itslot' : LocalIntSlot env m' "it" (.int .i32) .i32 iv :=
    itslot.preserve_frameMod hfr (by
      intro ib iblk hlookupI hiblock hallowed
      exact (nNotIt nb ib hlookup hlookupI) hallowed.symm)
  have stored' : Libpsl.Contract.vectorSlot? p.tags m' (.ptr h'.storage 0) it =
      some (.ptr object 0) := by
    have hlt : h.storage < m.nextBlock := lt_nextBlock_of_some (h.array.choose_spec.1)
    have hread := hfr.readVal_of_notin p.tags hlt
      (fun heq => nNotStorage nb hlookup heq.symm)
      (vectorSlotOffset p.tags it) Libpsl.Contract.entryPtrTy
    unfold Libpsl.Contract.vectorSlot? at sourceSlot ⊢
    simp only [vectorSlotOffset, Int64.toInt_zero, Int.zero_add] at hread sourceSlot ⊢
    have hoff : ((it : Int) * (sizeofTy p.tags Libpsl.Contract.entryPtrTy : Int)) =
        ((it * sizeofTy p.tags Libpsl.Contract.entryPtrTy : Nat) : Int) := by exact_mod_cast rfl
    rw [hoff] at hread
    change readVal p.tags m' h.storage
      (Int64.ofInt ((it * sizeofTy p.tags Libpsl.Contract.entryPtrTy : Nat) : Int))
      Libpsl.Contract.entryPtrTy = some (.ptr object 0)
    rw [hread]
    exact sourceSlot
  have hvmod : ∀ vb, env.lookup "v" = some (vb, .ptr Libpsl.Contract.vectorTy) →
      mods'.conflicts vb 0 8 = false := by
    intro vb hvb
    rw [hmods]
    exact modSet_conflicts_cons_ne (nNotV nb vb hlookup hvb) rfl
  have himod : ∀ ib, env.lookup "it" = some (ib, .int .i32) →
      mods'.conflicts ib 0 4 = false := by
    intro ib hib
    rw [hmods]
    exact modSet_conflicts_cons_ne (nNotIt nb ib hlookup hib) rfl
  have hhead : mods'.conflicts h'.vector
      (Int64.ofInt (Int64.toInt 0 + 8)) (sizeofTy p.tags (.ptr Libpsl.Contract.entryPtrTy)) = false := by
    rw [hmods]
    exact modSet_conflicts_cons_ne (nNotVector nb hlookup) rfl
  have hslot : mods'.conflicts h'.storage (vectorSlotOffset p.tags it) 8 = false := by
    rw [hmods]
    exact modSet_conflicts_cons_ne (nNotStorage nb hlookup) rfl
  exact h'.entryReadExprAt (index := "it") (i := it) (iv := iv)
    (out := .ptr object 0) vslot' itslot'
    itRep itBound stored'
    hvmod himod hhead hslot

/-- Compose the real destination lvalue with a source-derived pending-slot read and a concrete
pointer store. This is the full `.eval` rule for the source keep assignment; the caller supplies
only the heap write fact at the already evaluated destination. -/
theorem suffixMergeKeepExpr_eval
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {Post : Val → CTy → Mem → OSState → ModSet → Prop}
    {Pl : BlockId → Int64 → CTy → Option PtrOrigin → Mem → OSState → ModSet → Prop}
    {object : BlockId}
    (hl : LvalSpec p cfg ext Q env blks m os []
      (.index (.arrow (.var "v") "entry") (.incDec .preInc (.var "n"))) Pl)
    (hread : ∀ b off ty origin m1 os1 mods1, Pl b off ty origin m1 os1 mods1 →
      PureExprSpec p cfg ext Q env blks m1 os1 mods1
        (.index (.arrow (.var "v") "entry") (.var "it"))
        (fun v rty => v = .ptr object 0 ∧ rty = Libpsl.Contract.entryPtrTy.decay))
    (hty : ∀ b off ty origin m1 os1 mods1, Pl b off ty origin m1 os1 mods1 →
      ty = Libpsl.Contract.entryPtrTy)
    (hwrite : ∀ b off ty origin m1 os1 mods1, Pl b off ty origin m1 os1 mods1 →
      ty = Libpsl.Contract.entryPtrTy →
      mods1.conflicts b off (sizeofTy p.tags ty) = false ∧
      ∃ m2, Sem.writePlace p.tags m1 b off ty
          (.rval (.ptr object 0) Libpsl.Contract.entryPtrTy.decay) =
            some (.rval (.ptr object 0) ty, m2) ∧
        Post (.ptr object 0) ty m2 os1 (⟨b, off, sizeofTy p.tags ty⟩ :: mods1)) :
    ExprSpec p cfg ext Q env blks m os [] suffixMergeKeepExpr Post := by
  unfold suffixMergeKeepExpr
  apply ExprSpec.assign_eq hl
  intro b off ty origin m1 os1 mods1 hpl
  have hr := (hread b off ty origin m1 os1 mods1 hpl).to_expr
  intro fs ctx cont hcont
  refine hr fs ctx cont ?_
  intro rv rty m2 os2 mods2 hpost
  rcases hpost with ⟨⟨hrv, hrt⟩, hm, hos, hmods⟩
  subst rv
  subst rty
  subst m2
  subst os2
  subst mods2
  obtain ⟨hnc, m3, hwp, hpost⟩ := hwrite b off ty origin m1 os1 mods1 hpl
    (hty b off ty origin m1 os1 mods1 hpl)
  exact hcont (.ptr object 0) Libpsl.Contract.entryPtrTy.decay m1 os1 mods1
    ⟨hnc, .ptr object 0, m3, hwp, hpost⟩

/-- The concrete keep assignment, including the RHS load and the destination pointer store.
The postcondition records the actual destination slot readback; it imposes no separation between
source and destination, so the in-place case `it = n+1` is included. -/
theorem suffixMergeKeepAssignment_actual
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {h : MergeHeader p.tags m}
    {n it : Nat} {old itBV : BitVec 32} {object : BlockId}
    (vslot : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy)
      Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (nslot : LocalIntSlot env m "n" (.int .i32) .i32 old)
    (itslot : LocalIntSlot env m "it" (.int .i32) .i32 itBV)
    (nrep : old.toInt = (n : Int)) (itrep : itBV.toInt = (it : Int))
    (nhi : (n : Int) + 1 < 2 ^ 31)
    (sourceSlot : Libpsl.Contract.vectorSlot? p.tags m (.ptr h.storage 0) it =
      some (.ptr object 0))
    (itI32 : it < 2 ^ 31) (itBound : it < h.capacity)
    (nNotVector : ∀ nb, env.lookup "n" = some (nb, .int .i32) → nb ≠ h.vector)
    (nNotStorage : ∀ nb, env.lookup "n" = some (nb, .int .i32) → nb ≠ h.storage)
    (nNotV : ∀ nb vb, env.lookup "n" = some (nb, .int .i32) →
      env.lookup "v" = some (vb, .ptr Libpsl.Contract.vectorTy) → nb ≠ vb)
    (nNotIt : ∀ nb ib, env.lookup "n" = some (nb, .int .i32) →
      env.lookup "it" = some (ib, .int .i32) → nb ≠ ib)
    (destBounds : ∃ blk, m.blocks h.storage = some blk ∧ (n + 2) * 8 ≤ blk.size)
    (destAligned : ∀ blk, m.blocks h.storage = some blk →
      Mem.isAligned blk (vectorSlotOffset p.tags (n + 1)) 8 = true) :
    ExprSpec p cfg ext Q env blks m os [] suffixMergeKeepExpr
      (fun _ _ m' os' _ =>
        Libpsl.Contract.vectorSlot? p.tags m' (.ptr h.storage 0) (n + 1) =
          some (.ptr object 0) ∧ os' = os) := by
  obtain ⟨new, hadd, newRep⟩ := i32PreIncEval nrep nhi
  have destLval := suffixMergeKeepDestinationLval (p := p) (cfg := cfg) (ext := ext)
    (Q := Q) (env := env) (blks := blks) (m := m) (os := os) (h := h)
    (old := old) (new := new) (n := n) vslot nslot (by intros; rfl) hadd newRep
    nNotVector nNotStorage destBounds
  have rhs := suffixMergeKeepRhsAfterIncrement (p := p) (cfg := cfg) (ext := ext)
    (Q := Q) (env := env) (blks := blks) (m := m) (os := os) (h := h)
    (n := n) (it := it) (new := new) (iv := itBV) (object := object)
    vslot itslot itrep sourceSlot
    itI32 itBound nNotVector nNotStorage nNotV nNotIt
  have hty : ∀ b off ty origin m1 os1 mods1,
      suffixKeepDestinationPost env h n new os b off ty origin m1 os1 mods1 →
      ty = Libpsl.Contract.entryPtrTy := by
    intro b off ty origin m1 os1 mods1 hd
    exact hd.2.2.1
  have hwrite : ∀ b off ty origin m1 os1 mods1,
      suffixKeepDestinationPost env h n new os b off ty origin m1 os1 mods1 →
      ty = Libpsl.Contract.entryPtrTy →
      mods1.conflicts b off (sizeofTy p.tags ty) = false ∧
      ∃ m2, Sem.writePlace p.tags m1 b off ty
          (.rval (.ptr object 0) Libpsl.Contract.entryPtrTy.decay) =
            some (.rval (.ptr object 0) ty, m2) ∧
        (Libpsl.Contract.vectorSlot? p.tags m2 (.ptr h.storage 0) (n + 1) =
          some (.ptr object 0) ∧ os1 = os) := by
    intro b off ty origin m1 os1 mods1 hd hty
    rcases hd with ⟨rfl, rfl, rfl, nb, hlookup, nslot', hfr, hos, hmods⟩
    have hconf : mods1.conflicts h.storage (vectorSlotOffset p.tags (n + 1))
        (sizeofTy p.tags Libpsl.Contract.entryPtrTy) = false := by
      rw [hmods]
      exact modSet_conflicts_cons_ne (nNotStorage nb hlookup) rfl
    obtain ⟨blk0, hblk0, hsize⟩ := destBounds
    have hblk1 : m1.blocks h.storage = some blk0 := by
      rw [hfr.blocks_some_of_notin hblk0 (Ne.symm (nNotStorage nb hlookup))]
    have hoff : (vectorSlotOffset p.tags (n + 1)).toInt = ((n + 1) * 8 : Nat) := by
      have hlim : (n + 1) * 8 < ptrDiffLimit := by
        have := blk0.sizeLt
        omega
      rw [ptrDiffLimit_val] at hlim
      have heq := int64_ofInt_toInt (x := ((n + 1) * 8 : Int)) (by omega)
        (by exact_mod_cast hlim)
      simpa [vectorSlotOffset, Libpsl.Contract.entryPtrTy] using heq
    have hin : Mem.inBounds blk0 (vectorSlotOffset p.tags (n + 1)) 8 = true := by
      rw [inBounds_iff, hoff]
      exact ⟨by omega, by omega⟩
    obtain ⟨blkA, hblkA, _, hpermA, _⟩ := h.array
    have heq : blkA = blk0 := Option.some.inj (hblkA.symm.trans hblk0)
    subst blkA
    obtain ⟨m2, hwval, hwslot⟩ := suffixKeep_pointerWrite (object := object) hblk1 hpermA
      (destAligned blk0 hblk0) hin
    have hcast : Sem.castVal m1 Libpsl.Contract.entryPtrTy (.ptr object 0) =
        some (.ptr object 0) := castVal_ptr_eq rfl object 0
    have hwp : Sem.writePlace p.tags m1 h.storage (vectorSlotOffset p.tags (n + 1))
        Libpsl.Contract.entryPtrTy
        (.rval (.ptr object 0) Libpsl.Contract.entryPtrTy.decay) =
          some (.rval (.ptr object 0) Libpsl.Contract.entryPtrTy, m2) := by
      change (do
        let cv ← Sem.castVal m1 Libpsl.Contract.entryPtrTy (.ptr object 0)
        let m3 ← Sem.writeVal m1 h.storage (vectorSlotOffset p.tags (n + 1))
          Libpsl.Contract.entryPtrTy cv
        pure (ExprRes.rval cv Libpsl.Contract.entryPtrTy, m3)) = _
      simp [hcast, hwval]
    exact ⟨hconf, m2, hwp, hwslot, hos⟩
  have rhs' : ∀ b off ty origin m1 os1 mods1,
      suffixKeepDestinationPost env h n new os b off ty origin m1 os1 mods1 →
      PureExprSpec p cfg ext Q env blks m1 os1 mods1
        (.index (.arrow (.var "v") "entry") (.var "it"))
        (fun v rty => v = .ptr object 0 ∧ rty = Libpsl.Contract.entryPtrTy.decay) := by
    intro b off ty origin m1 os1 mods1 hd
    exact rhs m1 os1 mods1 b off ty origin hd
  exact suffixMergeKeepExpr_eval (p := p) (cfg := cfg) (ext := ext)
    (Q := Q) (env := env) (blks := blks) (m := m) (os := os)
    (Post := fun _ _ m' os' _ =>
      Libpsl.Contract.vectorSlot? p.tags m' (.ptr h.storage 0) (n + 1) =
        some (.ptr object 0) ∧ os' = os)
    (Pl := suffixKeepDestinationPost env h n new os) (object := object)
    destLval rhs' hty hwrite

end Libpsl.Proof.Loader
