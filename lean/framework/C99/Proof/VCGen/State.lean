import C99.Proof.VCGen.Ops

/-!
# Symbolic State and Scoped Frame Refinement (`C99.Proof.VCGen.State`)

Verus-inspired register-promoted local variable map (`RegEnv`), clean heap/global
state (`SymState`), lexical stack frame refinement (`Refines`), and sequence-point
mod-set tracking (`ModsOK`). 100% zlib-agnostic.
-/

namespace C99.Proof.VCGen

open C99 C99.Sem C99.Proof

/-! ## Pure Functional Register Environment (`RegEnv`) -/

abbrev RegEnv := List (String × Val × CTy)

namespace RegEnv

def lookup : RegEnv → String → Option (Val × CTy)
  | [], _ => none
  | (y, v, ty) :: rest, x => if y == x then some (v, ty) else lookup rest x

def set : RegEnv → String → Val → CTy → RegEnv
  | [], _, _, _ => []
  | (y, ov, oty) :: rest, x, nv, nty =>
    if y == x then (y, nv, nty) :: rest
    else (y, ov, oty) :: set rest x nv nty

@[simp] theorem length_set (r : RegEnv) (x : String) (v : Val) (ty : CTy) :
    (r.set x v ty).length = r.length := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, ov, oty⟩
    unfold set
    by_cases hy : (y == x) = true
    · simp [hy]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp [hyf, ih]

@[simp] theorem lookup_nil (x : String) : lookup [] x = none := rfl

@[simp] theorem lookup_cons (y : String) (v : Val) (ty : CTy) (rest : RegEnv) (x : String) :
    lookup ((y, v, ty) :: rest) x = if y == x then some (v, ty) else lookup rest x := rfl

@[simp] theorem set_cons (y : String) (ov nv : Val) (oty nty : CTy) (rest : RegEnv) (x : String) :
    set ((y, ov, oty) :: rest) x nv nty =
      if y == x then (y, nv, nty) :: rest else (y, ov, oty) :: set rest x nv nty := rfl

theorem lookup_set_eq {r : RegEnv} {x : String} {ov : Val} {oty nty : CTy} (nv : Val)
    (hl : r.lookup x = some (ov, oty)) :
    (r.set x nv nty).lookup x = some (nv, nty) := by
  induction r with
  | nil => cases hl
  | cons hd tl ih =>
    rcases hd with ⟨y, v, ty⟩
    by_cases hy : (y == x) = true
    · simp [hy]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp only [lookup_cons, hyf, Bool.false_eq_true, ↓reduceIte] at hl
      simp only [set_cons, hyf, Bool.false_eq_true, ↓reduceIte, lookup_cons]
      exact ih hl

theorem lookup_set_ne (r : RegEnv) {x y : String} (v : Val) (ty : CTy) (hne : x ≠ y) :
    (r.set x v ty).lookup y = r.lookup y := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨z, ov, oty⟩
    by_cases hzx : (z == x) = true
    · have hzx_eq : z = x := eq_of_beq hzx
      have hzy : (z == y) = false := beq_false_of_ne (hzx_eq ▸ hne)
      simp [hzx, hzy]
    · have hzxf : (z == x) = false := Bool.eq_false_iff.mpr hzx
      by_cases hzy : (z == y) = true
      · simp [hzxf, hzy]
      · have hzyf : (z == y) = false := Bool.eq_false_iff.mpr hzy
        simp [hzxf, hzyf, ih]

theorem drop_set_of_not_mem (r1 r2 : RegEnv) {x : String} (v : Val) (ty : CTy)
    (hnot : ∀ e ∈ r1, e.1 ≠ x) :
    ((r1 ++ r2).set x v ty).drop r1.length = r2.set x v ty := by
  induction r1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, ov, oty⟩
    have hyne : y ≠ x := hnot (y, ov, oty) (.head _)
    have hyf : (y == x) = false := beq_false_of_ne hyne
    simp only [List.cons_append, set_cons, hyf, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.drop_succ_cons]
    exact ih (fun e he => hnot e (.tail _ he))

end RegEnv

structure SymState where
  regs : RegEnv
  mem : Mem
  os : OSState

/-! ## Concrete Lexical Stack Frame Overlay (`FrameSlot`, `FrameScope`, `Refines`) -/

structure FrameSlot where
  name : String
  blk : BlockId
  ty : CTy

abbrev FrameScope := List FrameSlot

def FrameScope.blks (sc : FrameScope) : List BlockId :=
  sc.map (·.blk)

def allSlots (cur : FrameScope) (outer : List FrameScope) : List FrameSlot :=
  cur ++ outer.flatten

def allSlotBlks (cur : FrameScope) (outer : List FrameScope) : List BlockId :=
  (allSlots cur outer).map (·.blk)

def slotsEnv (slots : List FrameSlot) (baseEnv : Env) : Env :=
  slots.map (fun sl => (sl.name, sl.blk, sl.ty)) ++ baseEnv

def dropBlks (m : Mem) (bs : List BlockId) : Mem :=
  { blocks := fun b => if b ∈ bs then none else m.blocks b
    nextBlock := m.nextBlock
    fresh := by
      intro b hb
      split
      · rfl
      · exact m.fresh b hb }

@[simp] theorem dropBlks_nextBlock (m : Mem) (bs : List BlockId) :
    (dropBlks m bs).nextBlock = m.nextBlock := rfl

theorem dropBlks_blocks_not_mem (m : Mem) (bs : List BlockId) {b : BlockId} (hnot : b ∉ bs) :
    (dropBlks m bs).blocks b = m.blocks b := by
  simp [dropBlks, hnot]

theorem dropBlks_blocks_mem (m : Mem) (bs : List BlockId) {b : BlockId} (hmem : b ∈ bs) :
    (dropBlks m bs).blocks b = none := by
  simp [dropBlks, hmem]

@[simp] theorem dropBlks_nil (m : Mem) : dropBlks m [] = m := by
  cases m; rfl

theorem readVal_stripConst (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (ty : CTy) :
    Sem.readVal tags m b off ty.stripConst = Sem.readVal tags m b off ty := by
  unfold Sem.readVal
  rw [stripConst_unqual]

/-- Lockstep correspondence between concrete stack slots and register-promoted `RegEnv`. -/
inductive SlotsMatch (tags : TypeEnv) (m : Mem) : List FrameSlot → RegEnv → Prop where
  | nil : SlotsMatch tags m [] []
  | cons {sl : FrameSlot} {x : String} {v : Val} {ty : CTy}
      {restSlots : List FrameSlot} {restRegs : RegEnv} :
      sl.name = x →
      sl.ty = ty →
      (∃ blk, m.blocks sl.blk = some blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧
        Mem.inBounds blk 0 (sizeofTy tags ty) = true ∧
        (0 < alignofTy tags ty → Mem.isAligned blk 0 (alignofTy tags ty) = true)) →
      (v ≠ .undef → Sem.readVal tags m sl.blk 0 ty = some v) →
      SlotsMatch tags m restSlots restRegs →
      SlotsMatch tags m (sl :: restSlots) ((x, v, ty) :: restRegs)

theorem SlotsMatch.length_eq {tags : TypeEnv} {m : Mem} {slots : List FrameSlot} {regs : RegEnv}
    (h : SlotsMatch tags m slots regs) : slots.length = regs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

theorem SlotsMatch.blocks_some {tags : TypeEnv} {m : Mem} {slots : List FrameSlot} {regs : RegEnv}
    (hm : SlotsMatch tags m slots regs) {sl : FrameSlot} (hsl : sl ∈ slots) :
    ∃ blk, m.blocks sl.blk = some blk ∧ blk.kind = .stack ∧ blk.perm = .rw := by
  induction hm with
  | nil => cases hsl
  | cons _ _ hblk _ _ ih =>
    rcases List.mem_cons.mp hsl with rfl | hmem
    · rcases hblk with ⟨blk, hb, hk, hp, _⟩
      exact ⟨blk, hb, hk, hp⟩
    · exact ih hmem

theorem SlotsMatch.of_blocks_agree {tags : TypeEnv} {m1 m2 : Mem}
    {slots : List FrameSlot} {regs : RegEnv}
    (hm : SlotsMatch tags m1 slots regs)
    (hagree : ∀ sl ∈ slots, m2.blocks sl.blk = m1.blocks sl.blk) :
    SlotsMatch tags m2 slots regs := by
  induction hm with
  | nil => exact .nil
  | @cons sl x v ty restS restR hn ht hblk hrd _ ih =>
    have heq := hagree sl (.head _)
    refine .cons hn ht ?_ ?_ (ih (fun s hs => hagree s (.tail _ hs)))
    · rcases hblk with ⟨blk, hb, hk, hp, hin, hal⟩
      exact ⟨blk, heq ▸ hb, hk, hp, hin, hal⟩
    · intro hne
      have hrd1 := hrd hne
      unfold Sem.readVal Mem.readBytes at hrd1 ⊢
      rw [heq]
      exact hrd1

theorem SlotsMatch.lookup {tags : TypeEnv} {m : Mem} {slots : List FrameSlot} {regs : RegEnv}
    (hm : SlotsMatch tags m slots regs) {baseEnv : Env} {x : String} {v : Val} {ty : CTy}
    (hl : regs.lookup x = some (v, ty)) :
    ∃ sl ∈ slots, sl.name = x ∧ sl.ty = ty ∧
      (slotsEnv slots baseEnv).lookup x = some (sl.blk, ty) ∧
      (v ≠ .undef → Sem.readVal tags m sl.blk 0 ty = some v) := by
  induction hm with
  | nil => cases hl
  | @cons sl y ov oty restS restR hn ht hblk hrd _ ih =>
    subst y oty
    by_cases hname : (sl.name == x) = true
    · simp only [RegEnv.lookup_cons, hname, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      have hxs : sl.name = x := eq_of_beq hname
      refine ⟨sl, .head _, hxs, rfl, ?_, hrd⟩
      simp [slotsEnv, hxs]
    · have hnf : (sl.name == x) = false := Bool.eq_false_iff.mpr hname
      simp only [RegEnv.lookup_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨sl', hsl', hn', hty', henv', hrd'⟩ := ih hl
      have hne : x ≠ sl.name := fun heq => hname (heq ▸ beq_self_eq_true x)
      have hxf : (x == sl.name) = false := beq_false_of_ne hne
      refine ⟨sl', .tail _ hsl', hn', hty', ?_, hrd'⟩
      simpa [slotsEnv, List.lookup, hxf] using henv'

theorem SlotsMatch.drop {tags : TypeEnv} {m : Mem} {s1 s2 : List FrameSlot} {regs : RegEnv}
    (hm : SlotsMatch tags m (s1 ++ s2) regs) :
    SlotsMatch tags m s2 (regs.drop s1.length) := by
  induction s1 generalizing regs with
  | nil => exact hm
  | cons sl tl ih =>
    cases hm with
    | cons _ _ _ _ hrest =>
      simpa using ih hrest

theorem SlotsMatch.append_iff {tags : TypeEnv} {m : Mem} {s1 s2 : List FrameSlot} {regs : RegEnv} :
    SlotsMatch tags m (s1 ++ s2) regs ↔
      SlotsMatch tags m s1 (regs.take s1.length) ∧ SlotsMatch tags m s2 (regs.drop s1.length) := by
  constructor
  · intro h
    induction s1 generalizing regs with
    | nil => exact ⟨.nil, h⟩
    | cons sl tl ih =>
      cases h with
      | cons hn ht hblk hrd hrest =>
        obtain ⟨htake, hdrop⟩ := ih hrest
        exact ⟨.cons hn ht hblk hrd htake, hdrop⟩
  · rintro ⟨h1, h2⟩
    induction s1 generalizing regs with
    | nil => exact h2
    | cons sl tl ih =>
      cases regs with
      | nil => cases h1
      | cons r rs =>
        cases h1 with
        | cons hn ht hblk hrd htake =>
          exact .cons hn ht hblk hrd (ih htake (by simpa using h2))

theorem writePlace_rval_scalar {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val} {vty : CTy}
    (ht : ValScalarTyped ty v)
    (hw : Sem.writeVal m b off ty v = some m') :
    Sem.writePlace tags m b off ty (.rval v vty) = some (.rval v ty, m') := by
  have hc := ht.castVal_self m
  unfold Sem.writePlace
  unfold ValScalarTyped at ht
  cases hu : ty.unqual <;> simp [hu] at ht
  all_goals simp [hc, hw, bind, Option.bind, pure, Pure.pure]

/-- Refinement relation between abstract `SymState` and small-step `(env, blks, m)` inside `cur`/`outer`. -/
structure Refines (tags : TypeEnv) (baseEnv : Env) (cur : FrameScope) (outer : List FrameScope)
    (s : SymState) (env : Env) (blks : List BlockId) (m : Mem) : Prop where
  env_eq : env = slotsEnv (allSlots cur outer) baseEnv
  blks_eq : blks = cur.blks
  nodup_blks : (allSlotBlks cur outer).Nodup
  nextBlock_le : s.mem.nextBlock ≤ m.nextBlock
  slots_absent : ∀ b ∈ allSlotBlks cur outer, s.mem.blocks b = none ∧ b < m.nextBlock
  blocks_agree : ∀ b, b ∉ allSlotBlks cur outer → m.blocks b = s.mem.blocks b
  slots_match : SlotsMatch tags m (allSlots cur outer) s.regs

namespace Refines

theorem mem_blocks_some {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m) {b : BlockId} {blk : Block}
    (hb : s.mem.blocks b = some blk) :
    b ∉ allSlotBlks cur outer ∧ m.blocks b = some blk := by
  have hnot : b ∉ allSlotBlks cur outer := fun hmem => by
    have hnone := (hr.slots_absent b hmem).1
    rw [hb] at hnone
    cases hnone
  exact ⟨hnot, (hr.blocks_agree b hnot).trans hb⟩

theorem lookup_reg {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m) {x : String} {v : Val} {ty : CTy}
    (hl : s.regs.lookup x = some (v, ty)) :
    ∃ sl ∈ allSlots cur outer, sl.name = x ∧ sl.ty = ty ∧
      env.lookup x = some (sl.blk, ty) ∧
      (v ≠ .undef → Sem.readVal tags m sl.blk 0 ty = some v) := by
  obtain ⟨sl, hsl, hname, hty, henv, hrd⟩ := hr.slots_match.lookup (baseEnv := baseEnv) hl
  exact ⟨sl, hsl, hname, hty, hr.env_eq ▸ henv, hrd⟩

private theorem slotsMatch_set_first {tags : TypeEnv} {m : Mem}
    {slots : List FrameSlot} {regs : RegEnv} {x : String} {ov nv : Val} {ty : CTy}
    (hm : SlotsMatch tags m slots regs)
    (hnodup : (slots.map (·.blk)).Nodup)
    (hl : regs.lookup x = some (ov, ty))
    (hnc : ty.isConst = false)
    (ht : ValScalarTyped ty nv) :
    ∃ (sl : FrameSlot) (m' : Mem),
      sl ∈ slots ∧
      sl.name = x ∧
      sl.ty = ty ∧
      (∀ baseEnv, (slotsEnv slots baseEnv).lookup x = some (sl.blk, ty)) ∧
      Sem.writeVal m sl.blk 0 ty nv = some m' ∧
      SlotsMatch tags m' slots (regs.set x nv ty) ∧
      (∀ b, b ≠ sl.blk → m'.blocks b = m.blocks b) ∧
      m'.nextBlock = m.nextBlock := by
  induction hm with
  | nil => cases hl
  | @cons sl y curV curTy restS restR hn hty hblk hrd hrest ih =>
    subst y curTy
    rcases List.nodup_cons.mp hnodup with ⟨hnot_in, hnodup_rest⟩
    by_cases hx : (sl.name == x) = true
    · have hname_eq : sl.name = x := eq_of_beq hx
      simp only [RegEnv.lookup_cons, hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      rcases hblk with ⟨blk, hbm, hkind, hperm, hin, hal⟩
      obtain ⟨hal_pos, _⟩ := ht.align_eq_sizeof
      have hal' : Mem.isAligned blk 0 (alignofTy tags sl.ty) = true := hal hal_pos
      obtain ⟨m', hm', ⟨_, _, hwb⟩, hrd'⟩ :=
        writeVal_scalar_some hnc hbm hperm hin hal' ht
      have hne_all : ∀ s' ∈ restS, s'.blk ≠ sl.blk := fun s' hs' heq =>
        hnot_in (List.mem_map.mpr ⟨s', hs', heq⟩)
      have hne_blocks : ∀ b, b ≠ sl.blk → m'.blocks b = m.blocks b := fun b hne =>
        writeVal_blocks_ne hm' hne
      have henv_fn : ∀ baseEnv, (slotsEnv (sl :: restS) baseEnv).lookup x = some (sl.blk, sl.ty) :=
        fun baseEnv => by simp [slotsEnv, hname_eq]
      refine ⟨sl, m', .head _, hname_eq, rfl, henv_fn, hm', ?_, hne_blocks, writeVal_nextBlock hm'⟩
      simp only [RegEnv.set_cons, hx, ↓reduceIte]
      refine .cons rfl rfl ?_ (fun _ => hrd') ?_
      · exact ⟨_, writeBytes_blocks_eq hbm hwb, hkind, hperm, hin, hal⟩
      · exact hrest.of_blocks_agree (fun s' hs' => hne_blocks s'.blk (hne_all s' hs'))
    · have hxf : (sl.name == x) = false := Bool.eq_false_iff.mpr hx
      simp only [RegEnv.lookup_cons, hxf, Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨sl', m', hsl', hn', hty', henv', hm', hrest', hne_blocks, hnext⟩ :=
        ih hnodup_rest hl
      have hne_sl : sl.blk ≠ sl'.blk := fun heq =>
        hnot_in (List.mem_map.mpr ⟨sl', hsl', heq.symm⟩)
      have hagree_sl : m'.blocks sl.blk = m.blocks sl.blk := hne_blocks sl.blk hne_sl
      have hne_xs : x ≠ sl.name := fun heq => hx (heq ▸ beq_self_eq_true x)
      have hxsf : (x == sl.name) = false := beq_false_of_ne hne_xs
      have henv_fn : ∀ baseEnv, (slotsEnv (sl :: restS) baseEnv).lookup x = some (sl'.blk, ty) :=
        fun baseEnv => by simpa [slotsEnv, List.lookup, hxsf] using henv' baseEnv
      refine ⟨sl', m', .tail _ hsl', hn', hty', henv_fn, hm', ?_, hne_blocks, hnext⟩
      simp only [RegEnv.set_cons, hxf, Bool.false_eq_true, ↓reduceIte]
      rcases hblk with ⟨blk, hbm, hkind, hperm, hin, hal⟩
      refine .cons rfl rfl ⟨blk, hagree_sl ▸ hbm, hkind, hperm, hin, hal⟩ (fun hne => ?_) hrest'
      have hrd1 := hrd hne
      unfold Sem.readVal Mem.readBytes at hrd1 ⊢
      rw [hagree_sl]
      exact hrd1

theorem write_reg {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {x : String} {ov nv : Val} {ty : CTy}
    (hl : s.regs.lookup x = some (ov, ty))
    (hnc : ty.isConst = false) (ht : ValScalarTyped ty nv) :
    ∃ sl ∈ allSlots cur outer, ∃ m',
      sl.name = x ∧ sl.ty = ty ∧
      env.lookup x = some (sl.blk, ty) ∧
      Sem.writeVal m sl.blk 0 ty nv = some m' ∧
      Sem.writePlace tags m sl.blk 0 ty (.rval nv ty) = some (.rval nv ty, m') ∧
      Refines tags baseEnv cur outer { s with regs := s.regs.set x nv ty } env blks m' := by
  obtain ⟨sl, m', hsl, hname, hty, henv_fn, hwm, hmatch', hne_blocks, hnext⟩ :=
    slotsMatch_set_first hr.slots_match hr.nodup_blks hl hnc ht
  have hwrplace := writePlace_rval_scalar (tags := tags) (vty := ty) ht hwm
  refine ⟨sl, hsl, m', hname, hty, hr.env_eq ▸ henv_fn baseEnv, hwm, hwrplace, ?_⟩
  refine ⟨hr.env_eq, hr.blks_eq, hr.nodup_blks, by rw [hnext]; exact hr.nextBlock_le, ?_, ?_, hmatch'⟩
  · intro b hb
    exact ⟨(hr.slots_absent b hb).1, Nat.lt_of_lt_of_le (hr.slots_absent b hb).2 (Nat.le_of_eq hnext.symm)⟩
  · intro b hbnot
    have hne : b ≠ sl.blk := fun heq => hbnot (List.mem_map.mpr ⟨sl, hsl, heq.symm⟩)
    rw [hne_blocks b hne, hr.blocks_agree b hbnot]

theorem alloc_none {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m m1 : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {x : String} {ty : CTy} {base : UInt64} {bid : BlockId}
    (hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags ty))
    (hba : base.toNat % max 1 (alignofTy tags ty) = 0)
    (halloc : m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty))
      .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1)) :
    Refines tags baseEnv (⟨x, bid, ty⟩ :: cur) outer
      { s with regs := (x, .undef, ty) :: s.regs }
      ((x, bid, ty) :: env) (bid :: blks) m1 := by
  have hbid : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have hm1 : m1 = (m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty))
      .rw .stack base (fun _ => .undef) hsz hal hba).2 := (congrArg Prod.snd halloc).symm
  subst hbid hm1
  have hm1_eq : (m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty))
      .rw .stack base (fun _ => .undef) hsz hal hba).2.blocks m.nextBlock = _ :=
    alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hnot_in : m.nextBlock ∉ allSlotBlks cur outer := fun hmem =>
    Nat.lt_irrefl _ (hr.slots_absent m.nextBlock hmem).2
  have hsm_none : s.mem.blocks m.nextBlock = none := s.mem.fresh _ hr.nextBlock_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [slotsEnv, allSlots] using congrArg (fun e => (x, m.nextBlock, ty) :: e) hr.env_eq
  · simp [FrameScope.blks, hr.blks_eq]
  · simp only [allSlotBlks, allSlots, List.cons_append, List.map_cons, List.nodup_cons]
    exact ⟨hnot_in, hr.nodup_blks⟩
  · rw [alloc_snd_nextBlock]
    exact Nat.le_trans hr.nextBlock_le (Nat.le_succ _)
  · intro b hb
    simp only [allSlotBlks, allSlots, List.cons_append, List.map_cons, List.mem_cons] at hb
    rw [alloc_snd_nextBlock]
    rcases hb with rfl | hmem
    · exact ⟨hsm_none, Nat.lt_succ_self _⟩
    · exact ⟨(hr.slots_absent b hmem).1, Nat.lt_trans (hr.slots_absent b hmem).2 (Nat.lt_succ_self _)⟩
  · intro b hbnot
    simp only [allSlotBlks, allSlots, List.cons_append, List.map_cons, List.mem_cons, not_or] at hbnot
    rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hbnot.1]
    exact hr.blocks_agree b hbnot.2
  · refine .cons rfl rfl ?_ (fun hne => False.elim (hne rfl)) ?_
    · refine ⟨_, hm1_eq, rfl, rfl, ?_, ?_⟩
      · rw [inBounds_iff]
        have hz : (0 : Int64).toInt = 0 := rfl
        have hle_sz : sizeofTy tags ty ≤ max 1 (sizeofTy tags ty) := Nat.le_max_right _ _
        simp [hz, hle_sz]
      · intro hpos
        rw [isAligned_iff]
        have hz : (0 : Int64).toInt = 0 := rfl
        have hmax : max 1 (alignofTy tags ty) = alignofTy tags ty := Nat.max_eq_right hpos
        simp [hz, hpos]
        simpa [hmax] using hba
    · exact hr.slots_match.of_blocks_agree (fun sl hsl =>
        alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (fun heq => hnot_in (heq ▸ List.mem_map.mpr ⟨sl, hsl, rfl⟩)))

theorem alloc_some {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m m1 : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {x : String} {ty vty : CTy} {v : Val} {base : UInt64} {bid : BlockId}
    (ht : ValScalarTyped ty v)
    (hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags ty))
    (hba : base.toNat % max 1 (alignofTy tags ty) = 0)
    (halloc : m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty))
      .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1)) :
    ∃ r m2,
      Sem.writePlace tags m1 bid 0 ty.stripConst (.rval v vty) = some (r, m2) ∧
      Refines tags baseEnv (⟨x, bid, ty⟩ :: cur) outer
        { s with regs := (x, v, ty) :: s.regs }
        ((x, bid, ty) :: env) (bid :: blks) m2 := by
  have hr1 := hr.alloc_none (x := x) hsz hal hba halloc
  have hnc : ty.stripConst.isConst = false := stripConst_isConst ty
  have hts : ValScalarTyped ty.stripConst v := by
    unfold ValScalarTyped at ht ⊢
    rwa [stripConst_unqual]
  have hsz_eq : sizeofTy tags ty.stripConst = sizeofTy tags ty := by
    rw [← sizeofTy_unqual, stripConst_unqual, sizeofTy_unqual]
  have hal_eq : alignofTy tags ty.stripConst = alignofTy tags ty := by
    rw [← alignofTy_unqual, stripConst_unqual, alignofTy_unqual]
  obtain ⟨blk1, hm1, hkind, hperm, hin, hal_m1⟩ :=
    match hr1.slots_match with
    | .cons _ _ hblk _ _ => hblk
  have hrest1 : SlotsMatch tags m1 (allSlots cur outer) s.regs :=
    match hr1.slots_match with
    | .cons _ _ _ _ hrest => hrest
  obtain ⟨hal_pos, _⟩ := hts.align_eq_sizeof
  have hin' : Mem.inBounds blk1 0 (sizeofTy tags ty.stripConst) = true := by rwa [hsz_eq]
  have hal' : Mem.isAligned blk1 0 (alignofTy tags ty.stripConst) = true := by
    rw [hal_eq]; exact hal_m1 (by rwa [← hal_eq])
  obtain ⟨m2, hwm, _, hrd⟩ := writeVal_scalar_some hnc hm1 hperm hin' hal' hts
  have hwrplace := writePlace_rval_scalar (tags := tags) (vty := vty) hts hwm
  refine ⟨.rval v ty.stripConst, m2, hwrplace, ?_⟩
  have hnext : m2.nextBlock = m1.nextBlock := writeVal_nextBlock hwm
  have hbid : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have hnot_in : bid ∉ allSlotBlks cur outer := fun hmem =>
    Nat.lt_irrefl _ (hbid ▸ (hr.slots_absent bid hmem).2)
  refine ⟨hr1.env_eq, hr1.blks_eq, hr1.nodup_blks, ?_, ?_, ?_, ?_⟩
  · rw [hnext]; exact hr1.nextBlock_le
  · intro b hb
    exact ⟨(hr1.slots_absent b hb).1, hnext.symm ▸ (hr1.slots_absent b hb).2⟩
  · intro b hbnot
    simp only [allSlotBlks, allSlots, List.cons_append, List.map_cons, List.mem_cons, not_or] at hbnot
    rw [writeVal_blocks_ne hwm hbnot.1]
    exact hr1.blocks_agree b (by
      simp only [allSlotBlks, allSlots, List.cons_append, List.map_cons, List.mem_cons, not_or]
      exact hbnot)
  · obtain ⟨_, hw_bs⟩ := writeVal_writeBytes hwm
    have hbm2 := writeBytes_blocks_eq hm1 hw_bs
    have hrd_ty : Sem.readVal tags m2 bid 0 ty = some v := by
      rwa [← readVal_stripConst tags m2 bid 0 ty]
    refine .cons rfl rfl ⟨_, hbm2, hkind, hperm, hin, hal_m1⟩ (fun _ => hrd_ty) ?_
    exact hrest1.of_blocks_agree (fun sl hsl =>
      writeVal_blocks_ne hwm (fun heq => hnot_in (List.mem_map.mpr ⟨sl, hsl, heq⟩)))

theorem enter_block {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m) :
    Refines tags baseEnv [] (cur :: outer) s env [] m :=
  ⟨hr.env_eq, rfl, hr.nodup_blks, hr.nextBlock_le, hr.slots_absent, hr.blocks_agree, hr.slots_match⟩

private theorem not_mem_fst_of_nodup_append {α : Type} {l1 l2 : List α}
    (hnd : (l1 ++ l2).Nodup) {x : α} (hx : x ∈ l2) : x ∉ l1 := by
  induction l1 with
  | nil => simp
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hnot (List.mem_append_right _ hx)
    · exact ih hnd' htl

private theorem nodup_snd_of_append {α : Type} {l1 l2 : List α} (hnd : (l1 ++ l2).Nodup) :
    l2.Nodup := by
  induction l1 with
  | nil => exact hnd
  | cons _ _ ih => exact ih (List.nodup_cons.mp hnd).2

theorem exit_block {tags : TypeEnv} {baseEnv : Env} {cur sc : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur (sc :: outer) s env blks m) :
    Refines tags baseEnv sc outer { s with regs := s.regs.drop cur.length }
      (slotsEnv (allSlots sc outer) baseEnv) sc.blks (m.freeStack cur.blks) := by
  have hall_eq : allSlots cur (sc :: outer) = cur ++ allSlots sc outer := rfl
  have hblks_eq : allSlotBlks cur (sc :: outer) = cur.blks ++ allSlotBlks sc outer := by
    simp [allSlotBlks, FrameScope.blks, allSlots, List.map_append]
  have hnd_full : (cur.blks ++ allSlotBlks sc outer).Nodup := hblks_eq ▸ hr.nodup_blks
  have hdisj : ∀ b ∈ allSlotBlks sc outer, b ∉ cur.blks := fun b hb =>
    not_mem_fst_of_nodup_append hnd_full hb
  refine ⟨rfl, rfl, nodup_snd_of_append hnd_full, ?_, ?_, ?_, ?_⟩
  · rw [freeStack_nextBlock]; exact hr.nextBlock_le
  · intro b hb
    have hb' : b ∈ allSlotBlks cur (sc :: outer) := by
      rw [hblks_eq]; exact List.mem_append_right _ hb
    rw [freeStack_nextBlock]
    exact hr.slots_absent b hb'
  · intro b hbnot
    by_cases hcur : b ∈ cur.blks
    · obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hcur
      have hsl_all : sl ∈ allSlots cur (sc :: outer) := List.mem_append_left _ hsl
      obtain ⟨blk, hbm, hkind, _⟩ := hr.slots_match.blocks_some hsl_all
      have hfs := freeStack_blocks_mem_stack m cur.blks hcur hbm hkind
      have hsb : sl.blk ∈ allSlotBlks cur (sc :: outer) :=
        List.mem_map.mpr ⟨sl, hsl_all, rfl⟩
      rw [hfs, (hr.slots_absent sl.blk hsb).1]
    · rw [freeStack_blocks_not_mem m cur.blks hcur]
      apply hr.blocks_agree b
      rw [hblks_eq, List.mem_append, not_or]
      exact ⟨hcur, hbnot⟩
  · have hm_drop : SlotsMatch tags m (allSlots sc outer) (s.regs.drop cur.length) :=
      SlotsMatch.drop (s1 := cur) (s2 := allSlots sc outer) (hall_eq ▸ hr.slots_match)
    refine hm_drop.of_blocks_agree (fun sl hsl => ?_)
    have hb_in : sl.blk ∈ allSlotBlks sc outer := List.mem_map.mpr ⟨sl, hsl, rfl⟩
    exact freeStack_blocks_not_mem m cur.blks (hdisj sl.blk hb_in)

def freeAllScopes (m : Mem) (cur : FrameScope) : List FrameScope → Mem
  | [] => m.freeStack cur.blks
  | sc :: rest => freeAllScopes (m.freeStack cur.blks) sc rest

theorem free_all_scopes {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope}
    {outer : List FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m) :
    (freeAllScopes m cur outer).nextBlock = m.nextBlock ∧
    s.mem.nextBlock ≤ m.nextBlock ∧
    ∀ b, (freeAllScopes m cur outer).blocks b = s.mem.blocks b := by
  induction outer generalizing cur s env blks m with
  | nil =>
    refine ⟨freeStack_nextBlock m cur.blks, hr.nextBlock_le, fun b => ?_⟩
    dsimp only [freeAllScopes]
    by_cases hcur : b ∈ cur.blks
    · obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hcur
      have hsl_all : sl ∈ allSlots cur [] := List.mem_append_left _ hsl
      obtain ⟨blk, hbm, hkind, _⟩ := hr.slots_match.blocks_some hsl_all
      have hsb : sl.blk ∈ allSlotBlks cur [] := List.mem_map.mpr ⟨sl, hsl_all, rfl⟩
      rw [freeStack_blocks_mem_stack m cur.blks hcur hbm hkind, (hr.slots_absent sl.blk hsb).1]
    · rw [freeStack_blocks_not_mem m cur.blks hcur]
      apply hr.blocks_agree b
      simpa [allSlotBlks, FrameScope.blks, allSlots] using hcur
  | cons sc rest ih =>
    obtain ⟨hnb, hle, heq⟩ := ih hr.exit_block
    exact ⟨hnb.trans (freeStack_nextBlock m cur.blks), hr.nextBlock_le, heq⟩

theorem roExt_of_blocks_eq {m0 m_clean m_out : Mem}
    (hro : ROExt m0 m_clean)
    (heq : ∀ b, m_out.blocks b = m_clean.blocks b)
    (hle : m_clean.nextBlock ≤ m_out.nextBlock) :
    ROExt m0 m_out := by
  refine ⟨Nat.le_trans hro.1 hle, ?_, ?_⟩
  · intro b hb
    rw [heq b, hro.2.1 b hb]
  · intro b blk hle' hbm
    rw [heq b] at hbm
    exact hro.2.2 b blk hle' hbm

theorem roExt_dropBlks {m_clean m m_after : Mem} {bs : List BlockId}
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (hro : ROExt m m_after) :
    ROExt m_clean (dropBlks m_after bs) := by
  refine ⟨Nat.le_trans hle (by rw [dropBlks_nextBlock]; exact hro.1), ?_, ?_⟩
  · intro b hb
    have hbm : m_after.blocks b = m.blocks b := hro.2.1 b (Nat.lt_of_lt_of_le hb hle)
    by_cases hbs : b ∈ bs
    · rw [dropBlks_blocks_mem _ _ hbs, habs b hbs]
    · rw [dropBlks_blocks_not_mem _ _ hbs, hbm, hagree b hbs]
  · intro b blk hle_c hbm
    by_cases hbs : b ∈ bs
    · rw [dropBlks_blocks_mem _ _ hbs] at hbm; cases hbm
    · rw [dropBlks_blocks_not_mem _ _ hbs] at hbm
      by_cases hlt : b < m.nextBlock
      · exfalso
        have heq1 : m_after.blocks b = m.blocks b := hro.2.1 b hlt
        have heq2 : m.blocks b = m_clean.blocks b := hagree b hbs
        have hnone := m_clean.fresh b hle_c
        rw [heq1, heq2, hnone] at hbm
        cases hbm
      · exact hro.2.2 b blk (Nat.le_of_not_lt hlt) hbm

theorem init (tags : TypeEnv) (baseEnv : Env) (m : Mem) (os : OSState) :
    Refines tags baseEnv [] [] { regs := [], mem := m, os := os } baseEnv [] m :=
  ⟨rfl, rfl, List.nodup_nil, Nat.le_refl _, (fun _ hb => by cases hb), (fun _ _ => rfl), .nil⟩

end Refines

theorem readVal_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (heq : m2.blocks b = m1.blocks b) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  have hrb : ∀ len, m2.readBytes b off len = m1.readBytes b off len := fun len => by
    unfold Mem.readBytes; simp only [heq]
  unfold Sem.readVal
  cases ty.unqual with
  | int _ | enumTy _ _ =>
    simp only [heq, bind, Option.bind]
    cases m1.blocks b <;> cases h : CTy.intKind? _ <;> simp only [hrb] <;> rfl
  | ptr _ =>
    simp only [heq, bind, Option.bind]
    cases m1.blocks b with
    | none => rfl
    | some blk => simp only [hrb]
  | fnPtr _ _ _ =>
    simp only [heq, bind, Option.bind]
    cases m1.blocks b with
    | none => rfl
    | some blk => simp only [hrb]
  | vaList => simp only [hrb]
  | bool => simp only [hrb]
  | bitField _ _ _ => simp only [hrb]
  | array _ _ | void | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _ | flt _ | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl

theorem readPlace_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {mods : ModSet} {w : Want}
    {b : BlockId} {off : Int64} {ty : CTy}
    (heq : m2.blocks b = m1.blocks b) :
    Sem.readPlace tags m2 mods w b off ty = Sem.readPlace tags m1 mods w b off ty := by
  unfold Sem.readPlace
  cases w with
  | lval => rfl
  | rval =>
    have hrb : ∀ len, m2.readBytes b off len = m1.readBytes b off len := fun len => by
      unfold Mem.readBytes; simp only [heq]
    have hrv := readVal_of_blocks_eq (tags := tags) (off := off) (ty := ty) heq
    cases ty.unqual <;> simp only [hrb, hrv]

namespace Refines

theorem read_mem {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {b : BlockId} {off : Int64} {ty : CTy} {blk : Block}
    (hb : s.mem.blocks b = some blk) :
    b ∉ allSlotBlks cur outer ∧
    m.blocks b = some blk ∧
    Sem.readVal tags m b off ty = Sem.readVal tags s.mem b off ty := by
  obtain ⟨hnot, hbm⟩ := hr.slots_absent |> fun _ => hr.mem_blocks_some hb
  exact ⟨hnot, hbm, readVal_of_blocks_eq (hbm.trans hb.symm)⟩

theorem readPlace_mem {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {mods : ModSet} {w : Want} {b : BlockId} {off : Int64} {ty : CTy} {blk : Block}
    (hb : s.mem.blocks b = some blk) :
    b ∉ allSlotBlks cur outer ∧
    Sem.readPlace tags m mods w b off ty = Sem.readPlace tags s.mem mods w b off ty := by
  obtain ⟨hnot, hbm⟩ := hr.mem_blocks_some hb
  exact ⟨hnot, readPlace_of_blocks_eq (hbm.trans hb.symm)⟩

theorem evalPtrAdd_mem {cfg : PointerConfig} {tags : TypeEnv} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {p : Val} {el : CTy} {idx : Int} {pv : Val}
    (h : Sem.evalPtrAdd cfg tags s.mem p el idx = some pv) :
    Sem.evalPtrAdd cfg tags m p el idx = some pv := by
  unfold Sem.evalPtrAdd at h ⊢
  by_cases hkz : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [hkz, ↓reduceIte] at h ⊢; exact h
  · have hkzf : (idx == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    simp only [hkzf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases p with
    | ptr b off =>
      dsimp only [bind, Option.bind] at h ⊢
      cases hb : s.mem.blocks b with
      | none => simp [hb] at h
      | some blk =>
        simp only [hb] at h
        rw [(hr.mem_blocks_some hb).2]
        exact h
    | _ => simp at h

theorem evalPtrDiff_mem {cfg : PointerConfig} {tags : TypeEnv} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {p q : Val} {el : CTy} {dv : Val}
    (h : Sem.evalPtrDiff cfg tags s.mem p q el = some dv) :
    Sem.evalPtrDiff cfg tags m p q el = some dv := by
  unfold Sem.evalPtrDiff at h ⊢
  cases p <;> cases q <;> try exact h
  next b1 o1 b2 o2 =>
    dsimp only [bind, Option.bind, guard, Pure.pure] at h ⊢
    by_cases hbeq : (b1 == b2) = true
    · simp only [hbeq, ↓reduceIte] at h ⊢
      cases hb : s.mem.blocks b1 with
      | none => simp [hb] at h
      | some blk =>
        simp only [hb] at h
        rw [(hr.mem_blocks_some hb).2]
        exact h
    · have hbf : (b1 == b2) = false := Bool.eq_false_iff.mpr hbeq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      cases h

theorem evalPtrCmp_mem {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {op : BinOp} {p q rv : Val}
    (h : Sem.evalPtrCmp s.mem op p q = some rv) :
    Sem.evalPtrCmp m op p q = some rv := by
  unfold Sem.evalPtrCmp at h ⊢
  cases op with
  | lt | le | gt | ge =>
    cases p <;> cases q <;> try exact h
    next b1 o1 b2 o2 =>
      dsimp only [bind, Option.bind, guard, Pure.pure] at h ⊢
      by_cases hbeq : (b1 == b2) = true
      · simp only [hbeq, ↓reduceIte] at h ⊢
        cases hb : s.mem.blocks b1 with
        | none => simp [hb] at h
        | some blk =>
          simp only [hb] at h
          rw [(hr.mem_blocks_some hb).2]
          exact h
      · have hbf : (b1 == b2) = false := Bool.eq_false_iff.mpr hbeq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        cases h
  | _ => exact h

theorem applyBinary_mem {cfg : PointerConfig} {tags : TypeEnv} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {op : BinOp} {v1 : Val} {t1 : CTy} {v2 : Val} {t2 : CTy} {res : Val × CTy}
    (h : Sem.applyBinary cfg tags s.mem op v1 t1 v2 t2 = some res) :
    Sem.applyBinary cfg tags m op v1 t1 v2 t2 = some res := by
  unfold Sem.applyBinary at h ⊢
  dsimp only at h ⊢
  split
  · next hptr =>
    simp only [hptr, ↓reduceIte] at h ⊢
    cases op with
    | add =>
      by_cases ht1 : t1.isPtr = true
      · simp only [ht1, ↓reduceIte] at h ⊢
        cases hvi : Sem.valAsInt? v2 with
        | none => cases hu1 : t1.unqual <;> simp [hu1, hvi] at h
        | some p =>
          cases hu1 : t1.unqual <;> simp only [hu1, hvi] at h ⊢
          all_goals try cases h
          next el =>
            cases hv : Sem.evalPtrAdd cfg tags s.mem v1 el p.2 with
            | none => simp [hv] at h
            | some pv =>
              rw [hr.evalPtrAdd_mem hv]
              simpa [hv] using h
      · have ht1f : t1.isPtr = false := Bool.eq_false_iff.mpr ht1
        simp only [ht1f, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hvi : Sem.valAsInt? v1 with
        | none => cases hu2 : t2.unqual <;> simp [hu2, hvi] at h
        | some p =>
          cases hu2 : t2.unqual <;> simp only [hu2, hvi] at h ⊢
          all_goals try cases h
          next el =>
            cases hv : Sem.evalPtrAdd cfg tags s.mem v2 el p.2 with
            | none => simp [hv] at h
            | some pv =>
              rw [hr.evalPtrAdd_mem hv]
              simpa [hv] using h
    | sub =>
      by_cases h12 : (t1.isPtr && t2.isPtr) = true
      · simp only [h12, ↓reduceIte] at h ⊢
        cases hu1 : t1.unqual <;> simp only [hu1] at h ⊢
        all_goals try cases h
        next el =>
          cases hv : Sem.evalPtrDiff cfg tags s.mem v1 v2 el with
          | none => simp [hv] at h
          | some dv =>
            rw [hr.evalPtrDiff_mem hv]
            simpa [hv] using h
      · have h12f : (t1.isPtr && t2.isPtr) = false := Bool.eq_false_iff.mpr h12
        simp only [h12f, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases ht1 : t1.isPtr = true
        · simp only [ht1, ↓reduceIte] at h ⊢
          cases hvi : Sem.valAsInt? v2 with
          | none => cases hu1 : t1.unqual <;> simp [hu1, hvi] at h
          | some p =>
            cases hu1 : t1.unqual <;> simp only [hu1, hvi] at h ⊢
            all_goals try cases h
            next el =>
              cases hv : Sem.evalPtrAdd cfg tags s.mem v1 el (-p.2) with
              | none => simp [hv] at h
              | some pv =>
                rw [hr.evalPtrAdd_mem hv]
                simpa [hv] using h
        · have ht1f : t1.isPtr = false := Bool.eq_false_iff.mpr ht1
          simp only [ht1f, Bool.false_eq_true, ↓reduceIte] at h
          cases h
    | eq =>
      cases hv : Sem.evalPtrCmp s.mem .eq v1 v2 with
      | none => simp [hv] at h
      | some rv => rw [hr.evalPtrCmp_mem hv]; simpa [hv] using h
    | ne =>
      cases hv : Sem.evalPtrCmp s.mem .ne v1 v2 with
      | none => simp [hv] at h
      | some rv => rw [hr.evalPtrCmp_mem hv]; simpa [hv] using h
    | lt =>
      cases hv : Sem.evalPtrCmp s.mem .lt v1 v2 with
      | none => simp [hv] at h
      | some rv => rw [hr.evalPtrCmp_mem hv]; simpa [hv] using h
    | le =>
      cases hv : Sem.evalPtrCmp s.mem .le v1 v2 with
      | none => simp [hv] at h
      | some rv => rw [hr.evalPtrCmp_mem hv]; simpa [hv] using h
    | gt =>
      cases hv : Sem.evalPtrCmp s.mem .gt v1 v2 with
      | none => simp [hv] at h
      | some rv => rw [hr.evalPtrCmp_mem hv]; simpa [hv] using h
    | ge =>
      cases hv : Sem.evalPtrCmp s.mem .ge v1 v2 with
      | none => simp [hv] at h
      | some rv => rw [hr.evalPtrCmp_mem hv]; simpa [hv] using h
    | _ => cases h
  · next hptr =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact h

theorem castVal_mem {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {target : CTy} {v cv : Val}
    (h : Sem.castVal s.mem target v = some cv) :
    Sem.castVal m target v = some cv := by
  unfold Sem.castVal at h ⊢
  dsimp only at h ⊢
  by_cases hv : target.unqual.isVoid = true
  · simp only [hv, ↓reduceIte] at h ⊢; exact h
  · have hvf : target.unqual.isVoid = false := Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hk : target.unqual.intKind? with
    | none => simp only [hk] at h ⊢; exact h
    | some k =>
      simp only [hk] at h ⊢
      cases v with
      | ptr b off =>
        dsimp only at h ⊢
        unfold Mem.addrOf at h ⊢
        cases hb : s.mem.blocks b with
        | none => simp [hb] at h
        | some blk =>
          simp only [hb] at h
          rw [(hr.mem_blocks_some hb).2]
          exact h
      | _ => exact h

end Refines

private theorem writeBytes_eq_of_blocks_eq {m1 m2 m1' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (heq : m2.blocks b = m1.blocks b) (hw : m1.writeBytes b off bs = some m1') :
    ∃ m2', m2.writeBytes b off bs = some m2' ∧
      m2'.blocks b = m1'.blocks b ∧
      (∀ b', b' ≠ b → m2'.blocks b' = m2.blocks b') ∧
      m2'.nextBlock = m2.nextBlock := by
  unfold Mem.writeBytes at hw ⊢
  split at hw
  · cases hw
  · next blk1 hblk1 =>
    have hb2 : m2.blocks b = some blk1 := heq.trans hblk1
    split at hw
    · next hperm =>
      cases hw
      split
      · next hblk2 => rw [hb2] at hblk2; cases hblk2
      · next blk2 hblk2 =>
        rw [hb2, Option.some.injEq] at hblk2
        subst blk2
        simp only [hperm, ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_, rfl⟩
        · simp
        · intro b' hne; simp [hne]
    · cases hw

theorem writeVal_eq_of_blocks_eq {m1 m2 m1' : Mem} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (heq : m2.blocks b = m1.blocks b) (hw : Sem.writeVal m1 b off ty v = some m1') :
    ∃ m2', Sem.writeVal m2 b off ty v = some m2' ∧
      m2'.blocks b = m1'.blocks b ∧
      (∀ b', b' ≠ b → m2'.blocks b' = m2.blocks b') ∧
      m2'.nextBlock = m2.nextBlock := by
  unfold Sem.writeVal at hw ⊢
  by_cases hnc : ty.isConst = true
  · simp [hnc, bind, Option.bind, guard] at hw
  · have hncf : ty.isConst = false := Bool.eq_false_iff.mpr hnc
    simp only [hncf, Bool.not_false, guard_true, bind, Option.bind] at hw ⊢
    cases hb : m1.blocks b with
    | none => simp [hb] at hw
    | some blk =>
      have hb2 : m2.blocks b = some blk := heq.trans hb
      simp only [hb] at hw
      simp only [hb2]
      cases hu : ty.unqual with
      | int k =>
        simp only [hu, CTy.unqual, CTy.intKind?] at hw ⊢
        by_cases ha : Mem.isAligned blk off k.align = true
        · simp only [ha, guard_true] at hw ⊢
          cases hvi : Sem.valAsInt? v with
          | none => simp [hvi] at hw
          | some p =>
            simp only [hvi] at hw
            exact writeBytes_eq_of_blocks_eq heq hw
        · have haf : Mem.isAligned blk off k.align = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, guard, ↓reduceIte] at hw
          cases hw
      | enumTy tag isU =>
        simp only [hu, CTy.unqual, CTy.intKind?] at hw ⊢
        by_cases ha : Mem.isAligned blk off (if isU = true then IntKind.u32 else IntKind.i32).align = true
        · simp only [ha, guard_true] at hw ⊢
          cases hvi : Sem.valAsInt? v with
          | none => simp [hvi] at hw
          | some p =>
            simp only [hvi] at hw
            exact writeBytes_eq_of_blocks_eq heq hw
        · have haf : Mem.isAligned blk off (if isU = true then IntKind.u32 else IntKind.i32).align = false :=
            Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, guard, ↓reduceIte] at hw
          cases hw
      | ptr _ | fnPtr _ _ _ =>
        simp only [hu] at hw ⊢
        by_cases ha : Mem.isAligned blk off 8 = true
        · simp only [ha, guard_true] at hw ⊢
          cases v with
          | null => exact writeBytes_eq_of_blocks_eq heq hw
          | ptr pb poff =>
            simp only at hw ⊢
            first | cases hw | exact writeBytes_eq_of_blocks_eq heq hw
          | fnPtr s =>
            simp only at hw ⊢
            first | cases hw | exact writeBytes_eq_of_blocks_eq heq hw
          | int _ bv =>
            by_cases hz : (bv.toNat == 0) = true
            · simp only [hz, ↓reduceIte] at hw ⊢
              exact writeBytes_eq_of_blocks_eq heq hw
            · have hzf : (bv.toNat == 0) = false := Bool.eq_false_iff.mpr hz
              simp [hzf] at hw
          | _ => cases hw
        · have haf : Mem.isAligned blk off 8 = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, guard, ↓reduceIte] at hw
          cases hw
      | vaList =>
        simp only [hu] at hw ⊢
        cases v with
        | vaList bflag =>
          cases bflag
          · cases hw
          · exact writeBytes_eq_of_blocks_eq heq hw
        | _ => cases hw
      | bool =>
        simp only [hu] at hw ⊢
        cases hvi : Sem.valAsInt? v with
        | none => simp [hvi] at hw
        | some p =>
          simp only [hvi] at hw
          exact writeBytes_eq_of_blocks_eq heq hw
      | bitField base w sh =>
        have hrb2 : m2.readBytes b off ((sh + w + 7) / 8) = m1.readBytes b off ((sh + w + 7) / 8) := by
          unfold Mem.readBytes; simp only [heq]
        simp only [hu] at hw ⊢
        rw [hrb2]
        cases hvi : Sem.valAsInt? v with
        | none => simp [hvi] at hw
        | some p =>
          simp only [hvi] at hw
          cases hrb : m1.readBytes b off ((sh + w + 7) / 8) with
          | none => simp [hrb] at hw
          | some bs =>
            simp only [hrb] at hw
            cases hgo : Mem.decodeInt.go 0 0 bs with
            | none => simp [hgo] at hw
            | some raw =>
              simp only [hgo] at hw ⊢
              exact writeBytes_eq_of_blocks_eq heq hw
      | void | const_ _ | array _ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _ | flt _ | aligned _ _ | atomic _ | int128 _ | vector _ _ =>
        simp [hu] at hw

namespace Refines

theorem write_mem {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m m_clean' : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hw : Sem.writeVal s.mem b off ty v = some m_clean') :
    ∃ m', b ∉ allSlotBlks cur outer ∧
      Sem.writeVal m b off ty v = some m' ∧
      (∀ vty, ValScalarTyped ty v → Sem.writePlace tags m b off ty (.rval v vty) = some (.rval v ty, m')) ∧
      Refines tags baseEnv cur outer { s with mem := m_clean' } env blks m' := by
  obtain ⟨bs, hbs⟩ := writeVal_writeBytes hw
  have hblk_ex : ∃ blk, s.mem.blocks b = some blk := by
    unfold Mem.writeBytes at hbs
    split at hbs
    · cases hbs
    · next blk hblk => exact ⟨blk, hblk⟩
  obtain ⟨blk, hb⟩ := hblk_ex
  obtain ⟨hnot, hbm⟩ := hr.mem_blocks_some hb
  obtain ⟨m', hwm, hbeq, hne_m, hnext_m⟩ := writeVal_eq_of_blocks_eq (hbm.trans hb.symm) hw
  have hne_clean : ∀ b', b' ≠ b → m_clean'.blocks b' = s.mem.blocks b' := fun b' hne =>
    writeVal_blocks_ne hw hne
  have hnext_c : m_clean'.nextBlock = s.mem.nextBlock := writeVal_nextBlock hw
  refine ⟨m', hnot, hwm, (fun vty ht => writePlace_rval_scalar ht hwm), ?_⟩
  refine ⟨hr.env_eq, hr.blks_eq, hr.nodup_blks, ?_, ?_, ?_, ?_⟩
  · rw [hnext_c, hnext_m]; exact hr.nextBlock_le
  · intro sb hsb
    have hne : sb ≠ b := fun heq => hnot (heq ▸ hsb)
    rw [hne_clean sb hne, hnext_m]
    exact hr.slots_absent sb hsb
  · intro b' hbnot
    by_cases heq : b' = b
    · subst b'; exact hbeq
    · rw [hne_m b' heq, hne_clean b' heq]
      exact hr.blocks_agree b' hbnot
  · refine hr.slots_match.of_blocks_agree (fun sl hsl => ?_)
    have hne : sl.blk ≠ b := fun heq => hnot (heq ▸ List.mem_map.mpr ⟨sl, hsl, rfl⟩)
    exact hne_m sl.blk hne

theorem after_call {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m m_after : Mem} {os' : OSState}
    (hr : Refines tags baseEnv cur outer s env blks m)
    (hnext : m.nextBlock ≤ m_after.nextBlock)
    (hstack : ∀ b blk, m.blocks b = some blk → blk.kind = .stack → m_after.blocks b = some blk) :
    Refines tags baseEnv cur outer
      { regs := s.regs, mem := dropBlks m_after (allSlotBlks cur outer), os := os' }
      env blks m_after := by
  refine ⟨hr.env_eq, hr.blks_eq, hr.nodup_blks, ?_, ?_, ?_, ?_⟩
  · rw [dropBlks_nextBlock]; exact Nat.le_refl _
  · intro b hb
    exact ⟨dropBlks_blocks_mem _ _ hb, Nat.lt_of_lt_of_le (hr.slots_absent b hb).2 hnext⟩
  · intro b hbnot
    exact (dropBlks_blocks_not_mem _ _ hbnot).symm
  · refine hr.slots_match.of_blocks_agree (fun sl hsl => ?_)
    obtain ⟨blk, hbm, hkind, _⟩ := hr.slots_match.blocks_some hsl
    exact (hstack sl.blk blk hbm hkind).trans hbm.symm

private theorem mapM_loop_castVal_mem {tags : TypeEnv} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    (l : List (CTy × Val × CTy)) (acc out : List Val)
    (h : List.mapM.loop (m := Option) (fun (p : CTy × Val × CTy) => Sem.castVal s.mem p.1 p.2.1) l acc = some out) :
    List.mapM.loop (m := Option) (fun (p : CTy × Val × CTy) => Sem.castVal m p.1 p.2.1) l acc = some out := by
  induction l generalizing acc with
  | nil => exact h
  | cons hd tl ih =>
    unfold List.mapM.loop at h ⊢
    simp only [bind, Option.bind] at h ⊢
    cases hc : Sem.castVal s.mem hd.1 hd.2.1 with
    | none => simp [hc] at h
    | some cv =>
      simp only [hc] at h
      rw [hr.castVal_mem hc]
      exact ih (cv :: acc) h

theorem coerceCallArgs_mem {tags : TypeEnv} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {paramTys : List CTy} {variadic : Bool} {args : List (Val × CTy)} {out : List Val}
    (h : Sem.coerceCallArgs s.mem paramTys variadic args = some out) :
    Sem.coerceCallArgs m paramTys variadic args = some out := by
  unfold Sem.coerceCallArgs at h ⊢
  simp only [bind, Option.bind, pure, Pure.pure] at h ⊢
  by_cases hv : variadic = true
  · simp only [hv, ↓reduceIte] at h ⊢
    by_cases hlen : paramTys.length ≤ args.length
    · simp only [hlen, guard_true] at h ⊢
      cases hm : (paramTys.zip (args.take paramTys.length)).mapM (fun (pty, (v, _)) => Sem.castVal s.mem pty v) with
      | none => simp [hm] at h
      | some fx =>
        simp only [hm] at h
        have hm' : (paramTys.zip (args.take paramTys.length)).mapM (fun (pty, (v, _)) => Sem.castVal m pty v) = some fx :=
          mapM_loop_castVal_mem hr _ [] fx hm
        rw [hm']; exact h
    · simp [hlen, guard] at h
  · have hvf : variadic = false := Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hlen : (args.length == paramTys.length) = true
    · simp only [hlen, guard_true] at h ⊢
      exact mapM_loop_castVal_mem hr (paramTys.zip args) [] out h
    · have hlf : (args.length == paramTys.length) = false := Bool.eq_false_iff.mpr hlen
      simp [hlf, guard] at h

theorem alloc_some_writeVal {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m m1 : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {x : String} {ty : CTy} {v : Val} {base : UInt64} {bid : BlockId}
    (ht : ValScalarTyped ty v)
    (hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags ty))
    (hba : base.toNat % max 1 (alignofTy tags ty) = 0)
    (halloc : m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty))
      .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1)) :
    ∃ m2,
      Sem.writeVal m1 bid 0 ty.stripConst v = some m2 ∧
      Refines tags baseEnv (⟨x, bid, ty⟩ :: cur) outer
        { s with regs := (x, v, ty) :: s.regs }
        ((x, bid, ty) :: env) (bid :: blks) m2 := by
  obtain ⟨r, m2, hwp, hr2⟩ := hr.alloc_some (vty := ty) ht hsz hal hba halloc
  have hts : ValScalarTyped ty.stripConst v := by
    unfold ValScalarTyped at ht ⊢
    rwa [stripConst_unqual]
  have hwm : Sem.writeVal m1 bid 0 ty.stripConst v = some m2 := by
    unfold Sem.writePlace at hwp
    have hc := hts.castVal_self m1
    unfold ValScalarTyped at hts
    cases hu : ty.stripConst.unqual <;> simp [hu] at hts
    all_goals
      simp only [hu, hc, bind, Option.bind, pure, Pure.pure] at hwp
      cases hw : Sem.writeVal m1 bid 0 ty.stripConst v with
      | none => rw [hw] at hwp; cases hwp
      | some mw => rw [hw] at hwp; cases hwp; rfl
  exact ⟨m2, hwm, hr2⟩

end Refines

theorem ValScalarTyped.size_lt_ptrDiffLimit {tags : TypeEnv} {ty : CTy} {v : Val}
    (h : ValScalarTyped ty v) :
    max 1 (sizeofTy tags ty) < ptrDiffLimit := by
  unfold ValScalarTyped at h
  rw [← sizeofTy_unqual, ptrDiffLimit_val]
  cases hu : ty.unqual with
  | int k =>
    simp only [sizeofTy_int]
    cases k <;> decide
  | enumTy tag isU =>
    have hsz : sizeofTy tags (.enumTy tag isU) = 4 := by unfold sizeofTy sizeofAux; rfl
    rw [hsz]; decide
  | ptr _ =>
    simp only [sizeofTy_ptr]; decide
  | fnPtr r ps var =>
    have hsz : sizeofTy tags (.fnPtr r ps var) = 8 := by unfold sizeofTy sizeofAux; rfl
    rw [hsz]; decide
  | void | const_ _ | array _ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | vaList | typedef _ _ | bitField _ _ _ | bool | flt _ | aligned _ _ | atomic _ | int128 _ | vector _ _ =>
    simp [hu] at h

theorem ValScalarTyped.align_pos {tags : TypeEnv} {ty : CTy} {v : Val}
    (_h : ValScalarTyped ty v) :
    0 < max 1 (alignofTy tags ty) :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)

theorem pushCallParams_exists_of_scalar (tags : TypeEnv) (baseEnv : Env)
    (cur : FrameScope) (s : SymState) (env : Env) (blks : List BlockId) (m : Mem) (idx : Nat)
    (hr : Refines tags baseEnv cur [] s env blks m)
    (pvs : List (Param × Val))
    (ht : ∀ pv ∈ pvs, ValScalarTyped pv.1.ty pv.2) :
    ∃ callEnv callBlks m',
      pushCallParams tags m (fun _ => 0) idx pvs env blks = some (callEnv, callBlks, m') := by
  induction pvs generalizing cur s env blks m idx with
  | nil => exact ⟨env, blks, m, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, v⟩
    have hpv : ValScalarTyped p.ty v := ht (p, v) (.head _)
    have hsz : max 1 (sizeofTy tags p.ty) < ptrDiffLimit := hpv.size_lt_ptrDiffLimit
    have hal : 0 < max 1 (alignofTy tags p.ty) := hpv.align_pos
    have hba : ((fun _ : Nat => (0 : UInt64)) idx).toNat % max 1 (alignofTy tags p.ty) = 0 := Nat.zero_mod _
    obtain ⟨m2, hwm, hr2⟩ := hr.alloc_some_writeVal (x := p.name) (ty := p.ty) (v := v)
      (base := (fun _ : Nat => (0 : UInt64)) idx) (bid := m.nextBlock)
      (m1 := (m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
        .rw .stack ((fun _ : Nat => (0 : UInt64)) idx) (fun _ => .undef) hsz hal hba).2)
      hpv hsz hal hba rfl
    obtain ⟨cEnv, cBlks, cm', hc⟩ := ih _ _ _ _ m2 (idx + 1) hr2 (fun pv hp => ht pv (.tail _ hp))
    refine ⟨cEnv, cBlks, cm', ?_⟩
    rw [pushCallParams_cons (base := fun _ : Nat => (0 : UInt64)) (idx := idx) hsz hal hba hwm]
    exact hc

theorem Refines.of_pushCallParams {tags : TypeEnv} {baseEnv : Env}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {base : Nat → UInt64} {idx : Nat} {pvs : List (Param × Val)}
    {callEnv : Env} {callBlks : List BlockId} {m' : Mem}
    (hr : Refines tags baseEnv cur [] s env blks m)
    (ht : ∀ pv ∈ pvs, ValScalarTyped pv.1.ty pv.2)
    (hpush : pushCallParams tags m base idx pvs env blks = some (callEnv, callBlks, m')) :
    ∃ cur', Refines tags baseEnv cur' []
      { s with regs := pvs.reverse.map (fun pv => (pv.1.name, pv.2, pv.1.ty)) ++ s.regs }
      callEnv callBlks m' := by
  induction pvs generalizing cur s env blks m idx with
  | nil =>
    cases hpush
    exact ⟨cur, hr⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, v⟩
    have hpv : ValScalarTyped p.ty v := ht (p, v) (.head _)
    obtain ⟨hsz, hal, hba, m2, hw2, hrest⟩ := pushCallParams_cons_inv hpush
    obtain ⟨m2', hwm', hr2⟩ := hr.alloc_some_writeVal (x := p.name) (ty := p.ty) (v := v)
      (base := base idx) (bid := m.nextBlock)
      (m1 := (m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
        .rw .stack (base idx) (fun _ => .undef) hsz hal hba).2)
      hpv hsz hal hba rfl
    have heq_m2 : m2' = m2 := by
      rw [hwm'] at hw2
      cases hw2
      rfl
    subst heq_m2
    obtain ⟨cur', hrc⟩ := ih hr2 (fun pv hp => ht pv (.tail _ hp)) hrest
    refine ⟨cur', ?_⟩
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrc

/-! ## Sequence-Point Modification Tracking (`ModsOK`) -/

def ModsOK (cur : FrameScope) (outer : List FrameScope) (modVars : List String)
    (modHeap : List (BlockId × Int64 × Nat)) (mods : ModSet) : Prop :=
  ∀ e ∈ mods,
    (∃ sl ∈ allSlots cur outer, sl.blk = e.bid ∧ sl.name ∈ modVars) ∨
    (∃ p ∈ modHeap, e.bid = p.1 ∧ e.off = p.2.1 ∧ e.len = p.2.2 ∧ p.1 ∉ allSlotBlks cur outer)

private theorem slot_inj_of_nodup {slots : List FrameSlot} (hnd : (slots.map (·.blk)).Nodup)
    {s1 s2 : FrameSlot} (h1 : s1 ∈ slots) (h2 : s2 ∈ slots) (heq : s1.blk = s2.blk) :
    s1 = s2 := by
  induction slots with
  | nil => cases h1
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    rcases List.mem_cons.mp h1 with rfl | ht1 <;> rcases List.mem_cons.mp h2 with rfl | ht2
    · rfl
    · exfalso; exact hnot (List.mem_map.mpr ⟨s2, ht2, heq.symm⟩)
    · exfalso; exact hnot (List.mem_map.mpr ⟨s1, ht1, heq⟩)
    · exact ih hnd' ht1 ht2

namespace ModsOK

theorem nil (cur : FrameScope) (outer : List FrameScope)
    (modVars : List String) (modHeap : List (BlockId × Int64 × Nat)) :
    ModsOK cur outer modVars modHeap [] := fun _ h => by cases h

theorem no_conflict_var {cur : FrameScope} {outer : List FrameScope}
    {modVars : List String} {modHeap : List (BlockId × Int64 × Nat)} {mods : ModSet}
    (hm : ModsOK cur outer modVars modHeap mods)
    (hnd : (allSlotBlks cur outer).Nodup)
    {sl : FrameSlot} (hsl : sl ∈ allSlots cur outer) (hnot : sl.name ∉ modVars)
    (off : Int64) (sz : Nat) :
    mods.conflicts sl.blk off sz = false := by
  unfold ModSet.conflicts
  cases h : List.any mods (fun e => e.bid == sl.blk && !(e.off.toInt + ↑e.len ≤ off.toInt || off.toInt + ↑sz ≤ e.off.toInt)) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e, he, hc⟩ := List.any_eq_true.mp h
    have hbid : e.bid = sl.blk := eq_of_beq (Bool.and_eq_true _ _ |>.mp hc).1
    rcases hm e he with ⟨sl', hsl', hblk', hname'⟩ | ⟨p, _, hp_b, _, _, hp_not⟩
    · have heq := slot_inj_of_nodup hnd hsl hsl' (hbid.symm.trans hblk'.symm)
      subst heq
      exact hnot hname'
    · exact hp_not (hp_b ▸ hbid ▸ List.mem_map.mpr ⟨sl, hsl, rfl⟩)

theorem no_conflict_heap {cur : FrameScope} {outer : List FrameScope}
    {modVars : List String} {modHeap : List (BlockId × Int64 × Nat)} {mods : ModSet}
    (hm : ModsOK cur outer modVars modHeap mods)
    {b : BlockId} (hb_not : b ∉ allSlotBlks cur outer)
    (off : Int64) (sz : Nat)
    (hdisj : ∀ p ∈ modHeap, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ off.toInt ∨ off.toInt + (sz : Int) ≤ p.2.1.toInt) :
    mods.conflicts b off sz = false := by
  unfold ModSet.conflicts
  cases h : List.any mods (fun e => e.bid == b && !(e.off.toInt + ↑e.len ≤ off.toInt || off.toInt + ↑sz ≤ e.off.toInt)) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e, he, hc⟩ := List.any_eq_true.mp h
    rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hbeq, hnot_or⟩
    have hbid : e.bid = b := eq_of_beq hbeq
    rcases hm e he with ⟨sl, hsl, hblk, _⟩ | ⟨p, hp, hpb, hpo, hpl, _⟩
    · exact hb_not (hbid ▸ hblk ▸ List.mem_map.mpr ⟨sl, hsl, rfl⟩)
    · have hne_or := hdisj p hp
      have hbad : (e.off.toInt + ↑e.len ≤ off.toInt || off.toInt + ↑sz ≤ e.off.toInt) = false := by
        simpa [Bool.not_eq_true'] using hnot_or
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
      rw [hpb] at hbid
      rw [hpo, hpl] at hbad
      rcases hne_or with hne | hle1 | hle2
      · exact hne hbid
      · exact hbad.1 hle1
      · exact hbad.2 hle2

theorem cons_var {cur : FrameScope} {outer : List FrameScope}
    {modVars : List String} {modHeap : List (BlockId × Int64 × Nat)} {mods : ModSet}
    (hm : ModsOK cur outer modVars modHeap mods)
    {sl : FrameSlot} (hsl : sl ∈ allSlots cur outer) (off : Int64) (sz : Nat) :
    ModsOK cur outer (sl.name :: modVars) modHeap (⟨sl.blk, off, sz⟩ :: mods) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · exact Or.inl ⟨sl, hsl, rfl, .head _⟩
  · rcases hm e he' with ⟨sl', hsl', hblk', hm'⟩ | ⟨p, hp, h1, h2, h3, h4⟩
    · exact Or.inl ⟨sl', hsl', hblk', .tail _ hm'⟩
    · exact Or.inr ⟨p, hp, h1, h2, h3, h4⟩

theorem cons_heap {cur : FrameScope} {outer : List FrameScope}
    {modVars : List String} {modHeap : List (BlockId × Int64 × Nat)} {mods : ModSet}
    (hm : ModsOK cur outer modVars modHeap mods)
    {b : BlockId} (hnot : b ∉ allSlotBlks cur outer) (off : Int64) (sz : Nat) :
    ModsOK cur outer modVars ((b, off, sz) :: modHeap) (⟨b, off, sz⟩ :: mods) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · exact Or.inr ⟨(b, off, sz), .head _, rfl, rfl, rfl, hnot⟩
  · rcases hm e he' with ⟨sl', hsl', hblk', hm'⟩ | ⟨p, hp, h1, h2, h3, h4⟩
    · exact Or.inl ⟨sl', hsl', hblk', hm'⟩
    · exact Or.inr ⟨p, .tail _ hp, h1, h2, h3, h4⟩

end ModsOK

end C99.Proof.VCGen
