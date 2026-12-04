import Libpsl.Proof.Psl.Sep.BlockSim

/-!
# Single-Step and Multi-Step Backward Simulation for Hidden-Block Masking

Builds on `BlockSim.lean` (`MemSim`, `stepDet_sim`) to provide:
1. `MemHide hidden ms mr`: identity-permutation masked-memory relation (`ms.nextBlock = mr.nextBlock`,
   non-hidden blocks identical, hidden blocks absent in `ms` and `< mr.nextBlock`).
2. Bidirectional lifting of `Mem.alloc`, `Sem.writeVal`, `Sem.pushCallParams`, and `Sem.writePlace`
   under `MemHide`.
3. `step_sim_id` & `star_sim_id`: given a safe shadow execution `Safe prog cfg ext_s ss` and an
   extern-call simulation callback `hExt`, every real `Step` / `Star Step` starting from the unmasked
   state `sr` is UB-free, matches a shadow `Step` / `Star Step`, preserves `MemHide`, preserves all
   `hidden` blocks on non-ext steps, and maintains the caller's invariant `Inv`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Proof

/-! ## 1. Identity-Permutation Masked Memory (`MemHide`) -/

/-- Shadow memory `ms` equals real memory `mr` on every block not satisfying `hidden`,
has `none` on every `hidden` block, and shares the same `nextBlock` counter. -/
structure MemHide (hidden : BlockId → Prop) (ms mr : Mem) : Prop where
  nextBlock_eq : ms.nextBlock = mr.nextBlock
  nonhidden : ∀ b, ¬ hidden b → mr.blocks b = ms.blocks b
  hidden_none : ∀ b, hidden b → ms.blocks b = none
  hidden_lt : ∀ r, hidden r → r < mr.nextBlock

theorem MemHide.toMemSim {hidden : BlockId → Prop} {ms mr : Mem}
    (h : MemHide hidden ms mr) : MemSim .id hidden ms mr where
  nonhidden := fun b hb => by
    rw [BlockPerm.id_apply, h.nonhidden b hb]
    cases ms.blocks b <;> simp
  hidden_none := fun b hb => h.hidden_none b hb
  lt_next := fun b hlt => h.nextBlock_eq ▸ hlt
  hidden_lt := h.hidden_lt

theorem MemHide.ofMemSim {hidden : BlockId → Prop} {ms mr : Mem}
    (h : MemSim .id hidden ms mr) (hnxt : ms.nextBlock = mr.nextBlock) :
    MemHide hidden ms mr where
  nextBlock_eq := hnxt
  nonhidden := fun b hb => by
    have h1 := h.nonhidden b hb
    rw [BlockPerm.id_apply] at h1
    rw [h1]; cases ms.blocks b <;> simp
  hidden_none := fun b hb => h.hidden_none b hb
  hidden_lt := h.hidden_lt

theorem MemHide.blocks_eq_of_not_hidden {hidden : BlockId → Prop} {ms mr : Mem}
    (h : MemHide hidden ms mr) {b : BlockId} (hb : ¬ hidden b) :
    mr.blocks b = ms.blocks b :=
  h.nonhidden b hb

theorem MemHide.alloc {hidden : BlockId → Prop} {ms mr : Mem}
    (h : MemHide hidden ms mr)
    {sz al : Nat} {perm : Perm} {kind : AllocKind} {base : UInt64}
    {init : Nat → MemByte} (hs : sz < ptrDiffLimit) (ha : 0 < al) (hb : base.toNat % al = 0)
    {bs br : BlockId} {ms' mr' : Mem}
    (hsAlloc : ms.alloc sz al perm kind base init hs ha hb = (bs, ms'))
    (hrAlloc : mr.alloc sz al perm kind base init hs ha hb = (br, mr')) :
    bs = ms.nextBlock ∧ br = bs ∧ ¬ hidden bs ∧
    MemHide hidden ms' mr' ∧
    (∀ r, r ≠ bs → mr'.blocks r = mr.blocks r) ∧
    (∀ r, hidden r → mr'.blocks r = mr.blocks r) := by
  have hbs : bs = ms.nextBlock := (congrArg Prod.fst hsAlloc).symm
  have hms' : ms' = (ms.alloc sz al perm kind base init hs ha hb).2 := (congrArg Prod.snd hsAlloc).symm
  have hbr : br = mr.nextBlock := (congrArg Prod.fst hrAlloc).symm
  have hmr' : mr' = (mr.alloc sz al perm kind base init hs ha hb).2 := (congrArg Prod.snd hrAlloc).symm
  subst hbs hms' hbr hmr'
  have hbr_eq : mr.nextBlock = ms.nextBlock := h.nextBlock_eq.symm
  have hnh : ¬ hidden ms.nextBlock := fun hh =>
    Nat.lt_irrefl _ (h.nextBlock_eq ▸ h.hidden_lt _ hh)
  refine ⟨rfl, hbr_eq, hnh, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change ms.nextBlock + 1 = mr.nextBlock + 1; rw [h.nextBlock_eq]
  · intro b hnb
    by_cases hEq : b = ms.nextBlock
    · subst hEq
      have hEq' : ms.nextBlock = mr.nextBlock := h.nextBlock_eq
      rw [alloc_blocks_eq, hEq', alloc_blocks_eq]
    · have hne' : b ≠ mr.nextBlock := fun heq => hEq (heq.trans h.nextBlock_eq.symm)
      rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne', alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hEq]
      exact h.nonhidden b hnb
  · intro b hhb
    have hne : b ≠ ms.nextBlock := fun heq => hnh (heq ▸ hhb)
    rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne]
    exact h.hidden_none b hhb
  · intro r hr
    change r < mr.nextBlock + 1
    exact Nat.lt_succ_of_lt (h.hidden_lt r hr)
  · intro r hr
    have hr' : r ≠ mr.nextBlock := fun heq => hr (heq.trans h.nextBlock_eq.symm)
    exact alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hr'
  · intro r hr
    have hr' : r ≠ mr.nextBlock := Nat.ne_of_lt (h.hidden_lt r hr)
    exact alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hr'

/-! ## 2. Backward Lifting of `writeBytes`, `writeVal`, `pushCallParams`, and `writePlace` -/

theorem MemHide.writeBytes_rev {hidden : BlockId → Prop} {ms mr mr' : Mem}
    (h : MemHide hidden ms mr) {b : BlockId} {off : Int64} {bs : List MemByte}
    (hnh : ¬ hidden b) (hw : mr.writeBytes b off bs = some mr') :
    ∃ ms', ms.writeBytes b off bs = some ms' ∧
      MemHide hidden ms' mr' ∧
      (∀ r, r ≠ b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) := by
  have hbe : mr.blocks b = ms.blocks b := h.nonhidden b hnh
  have hms_ex : ∃ ms', ms.writeBytes b off bs = some ms' := by
    have h1 : ∃ blk, mr.blocks b = some blk ∧ (blk.perm == Perm.rw && Mem.inBounds blk off bs.length) = true := by
      unfold Mem.writeBytes at hw
      split at hw
      · cases hw
      · next blk hblk =>
        split at hw
        · next hc => exact ⟨blk, hblk, hc⟩
        · cases hw
    obtain ⟨blk, hblk, hc⟩ := h1
    have hsb : ms.blocks b = some blk := hbe.symm.trans hblk
    unfold Mem.writeBytes
    split
    · next hnone => rw [hsb] at hnone; cases hnone
    · next blk' hsome =>
      rw [hsb] at hsome; cases hsome
      simp only [hc, ↓reduceIte]
      exact ⟨_, rfl⟩
  obtain ⟨ms', hws⟩ := hms_ex
  obtain ⟨mr1, hwr1, hsim1, hne1, hhid1, hnxt1⟩ := h.toMemSim.writeBytes hws
  simp only [BlockPerm.id_apply, mapByte_id_list] at hwr1
  rw [hwr1, Option.some.injEq] at hw; subst hw
  have hms_nxt : ms'.nextBlock = ms.nextBlock := by
    unfold Mem.writeBytes at hws; split at hws
    · cases hws
    · split at hws
      · cases hws; rfl
      · cases hws
  exact ⟨ms', hws, MemHide.ofMemSim hsim1 (hms_nxt.trans (h.nextBlock_eq.trans hnxt1.symm)),
    hne1, hhid1⟩

theorem MemHide.readBytes_eq {hidden : BlockId → Prop} {ms mr : Mem}
    (h : MemHide hidden ms mr) {b : BlockId} (hnh : ¬ hidden b) (off : Int64) (n : Nat) :
    mr.readBytes b off n = ms.readBytes b off n := by
  unfold Mem.readBytes
  rw [h.nonhidden b hnh]

theorem MemHide.encodedBitField_eq {hidden : BlockId → Prop} {ms mr : Mem}
    (h : MemHide hidden ms mr) {b : BlockId} (hnh : ¬ hidden b)
    (off : Int64) (base : CTy) (w sh : Nat) (v : Val) :
    encodedBitField mr b off base w sh v = encodedBitField ms b off base w sh v := by
  unfold encodedBitField
  simp only [h.readBytes_eq hnh]

theorem MemHide.writeVal_rev {hidden : BlockId → Prop} {ms mr mr' : Mem}
    (h : MemHide hidden ms mr) {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hnh : ¬ hidden b) (hw : Sem.writeVal mr b off ty v = some mr') :
    ∃ ms', Sem.writeVal ms b off ty v = some ms' ∧
      MemHide hidden ms' mr' ∧
      (∀ r, r ≠ b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) := by
  have hms_ex : ∃ ms', Sem.writeVal ms b off ty v = some ms' := by
    have hbe : mr.blocks b = ms.blocks b := h.nonhidden b hnh
    have hwb : ∀ xs, mr.writeBytes b off xs = some mr' → ∃ ms', ms.writeBytes b off xs = some ms' :=
      fun xs hwx => let ⟨ms', hws, _⟩ := h.writeBytes_rev hnh hwx; ⟨ms', hws⟩
    unfold Sem.writeVal at hw ⊢
    by_cases hnc : (!ty.isConst) = true
    · simp only [hnc, guard, ↓reduceIte, pure, Pure.pure, Option.bind_eq_bind, Option.bind_some] at hw ⊢
      rw [← hbe]
      cases hmb : mr.blocks b with
      | none => rw [hmb] at hw; cases hw
      | some blk =>
        rw [hmb] at hw; dsimp only [Option.bind] at hw ⊢
        cases hu : ty.unqual with
        | int _ | enumTy _ _ =>
          simp only [hu] at hw ⊢
          cases hk : CTy.intKind? _ with
          | none => rw [hk] at hw; cases hw
          | some k =>
            rw [hk] at hw; dsimp only [Option.bind] at hw ⊢
            by_cases hal : Mem.isAligned blk off k.align = true
            · simp only [hal, ↓reduceIte] at hw ⊢
              cases hv : valAsInt? v with
              | none => rw [hv] at hw; cases hw
              | some p => rw [hv] at hw; exact hwb _ hw
            · simp [hal, failure] at hw
        | ptr _ =>
          simp only [hu] at hw ⊢
          by_cases hal : Mem.isAligned blk off 8 = true
          · simp only [hal, ↓reduceIte] at hw ⊢
            cases v with
            | null => exact hwb _ hw
            | ptr pb poff => exact hwb _ hw
            | int _ bv =>
              by_cases hz : (bv.toNat == 0) = true
              · simp only [hz, ↓reduceIte] at hw ⊢; exact hwb _ hw
              · simp [hz] at hw
            | _ => cases hw
          · simp [hal, failure] at hw
        | fnPtr _ _ _ =>
          simp only [hu] at hw ⊢
          by_cases hal : Mem.isAligned blk off 8 = true
          · simp only [hal, ↓reduceIte] at hw ⊢
            cases v with
            | null => exact hwb _ hw
            | fnPtr s => exact hwb _ hw
            | int _ bv =>
              by_cases hz : (bv.toNat == 0) = true
              · simp only [hz, ↓reduceIte] at hw ⊢; exact hwb _ hw
              · simp [hz] at hw
            | _ => cases hw
          · simp [hal, failure] at hw
        | vaList =>
          simp only [hu] at hw ⊢
          cases v with
          | vaList f =>
            cases f with
            | false => cases hw
            | true => exact hwb _ hw
          | _ => cases hw
        | bool =>
          simp only [hu] at hw ⊢
          cases hv : integerForStore? .bool v with
          | none => rw [hv] at hw; cases hw
          | some p => rw [hv] at hw; exact hwb _ hw
        | bitField base w sh =>
          simp only [hu] at hw ⊢
          rw [← h.encodedBitField_eq hnh]
          cases he : encodedBitField mr b off base w sh v with
          | none => rw [he] at hw; cases hw
          | some raw => rw [he] at hw; exact hwb _ hw
        | flt fk =>
          simp only [hu] at hw ⊢
          cases hik : fltIntKind? fk with
          | none => rw [hik] at hw; cases hw
          | some ik =>
            rw [hik] at hw; dsimp only at hw ⊢
            by_cases hal : Mem.isAligned blk off ik.align = true
            · simp only [hal, ↓reduceIte] at hw ⊢
              cases hv : floatBits? fk v with
              | none => rw [hv] at hw; cases hw
              | some p => rw [hv] at hw; exact hwb _ hw
            · simp [hal, failure] at hw
        | _ => simp [hu] at hw
    · simp [hnc, guard, failure] at hw
  obtain ⟨ms', hws⟩ := hms_ex
  obtain ⟨mr1, hwr1, hsim1, hne1, hhid1, hnxt1⟩ := h.toMemSim.writeVal hws
  simp only [BlockPerm.id_apply, mapVal_id] at hwr1
  rw [hwr1, Option.some.injEq] at hw; subst hw
  have hms_nxt : ms'.nextBlock = ms.nextBlock := C99.Proof.writeVal_nextBlock hws
  exact ⟨ms', hws, MemHide.ofMemSim hsim1 (hms_nxt.trans (h.nextBlock_eq.trans hnxt1.symm)),
    hne1, hhid1⟩

theorem MemHide.pushCallParams_fwd {hidden : BlockId → Prop} {tags : TypeEnv}
    {base : Nat → UInt64} :
    ∀ (idx : Nat) (ps : List (Param × Val)) (env : Env) (blks : List BlockId)
      {ms mr ms' : Mem} {callEnv : Env} {callBlks : List BlockId},
    MemHide hidden ms mr →
    (∀ b ∈ blks, ¬ hidden b) →
    pushCallParams tags ms base idx ps env blks = some (callEnv, callBlks, ms') →
    ∃ mr', pushCallParams tags mr base idx ps env blks = some (callEnv, callBlks, mr') ∧
      MemHide hidden ms' mr' ∧
      (∀ b ∈ callBlks, ¬ hidden b) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r)
  | _, [], _, _, _, _, _, _, _, hsim, hblks, hp => by
    cases hp; exact ⟨_, rfl, hsim, hblks, fun _ _ => rfl⟩
  | idx, (p, v) :: rest, env, blks, ms, mr, ms', callEnv, callBlks, hsim, hblks, hp => by
    unfold pushCallParams at hp ⊢
    dsimp only at hp ⊢
    split at hp
    · next hsz =>
      split at hp
      · next hal =>
        split at hp
        · next hba =>
          simp only [hsz, hal, hba, ↓reduceDIte]
          let sa := ms.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
            (base idx) (fun _ => .undef) hsz hal hba
          let ra := mr.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
            (base idx) (fun _ => .undef) hsz hal hba
          change (Sem.writeVal sa.2 sa.1 0 p.ty.stripConst v >>= fun m1 =>
            pushCallParams tags m1 base (idx + 1) rest ((p.name, sa.1, p.ty) :: env) (sa.1 :: blks)) =
            some (callEnv, callBlks, ms') at hp
          change ∃ mr', (Sem.writeVal ra.2 ra.1 0 p.ty.stripConst v >>= fun m1 =>
            pushCallParams tags m1 base (idx + 1) rest ((p.name, ra.1, p.ty) :: env) (ra.1 :: blks)) =
            some (callEnv, callBlks, mr') ∧ _
          obtain ⟨hbs, hbr, hnh, hsim1, _, hhid1⟩ := hsim.alloc hsz hal hba (ms' := sa.2) (mr' := ra.2) rfl rfl
          cases hw : Sem.writeVal sa.2 sa.1 0 p.ty.stripConst v with
          | none => rw [hw] at hp; cases hp
          | some ms2 =>
            rw [hw] at hp; simp only [Option.bind_eq_bind, Option.bind_some] at hp
            obtain ⟨mr2, hwr, hsim2, _, hhid2, hnxt2⟩ := hsim1.toMemSim.writeVal hw
            simp only [BlockPerm.id_apply, mapVal_id] at hwr
            have hms2_nxt : ms2.nextBlock = sa.2.nextBlock := C99.Proof.writeVal_nextBlock hw
            have hsim2' : MemHide hidden ms2 mr2 :=
              MemHide.ofMemSim hsim2 (hms2_nxt.trans (hsim1.nextBlock_eq.trans hnxt2.symm))
            have hbr' : ra.1 = sa.1 := hbr
            rw [hbr', hwr]; simp only [Option.bind_eq_bind, Option.bind_some]
            have hblks1 : ∀ b ∈ sa.1 :: blks, ¬ hidden b := fun b hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hnh
              · exact hblks b hm'
            obtain ⟨mr', hpr, hsim', hcb, hhid3⟩ :=
              MemHide.pushCallParams_fwd (idx + 1) rest ((p.name, sa.1, p.ty) :: env) (sa.1 :: blks)
                hsim2' hblks1 hp
            exact ⟨mr', hpr, hsim', hcb, fun r hr => (hhid3 r hr).trans ((hhid2 r hr).trans (hhid1 r hr))⟩
        · cases hp
      · cases hp
    · cases hp

theorem MemHide.pushCallParams_rev {hidden : BlockId → Prop} {tags : TypeEnv}
    {base : Nat → UInt64} :
    ∀ (idx : Nat) (ps : List (Param × Val)) (env : Env) (blks : List BlockId)
      {ms mr mr' : Mem} {callEnv : Env} {callBlks : List BlockId},
    MemHide hidden ms mr →
    (∀ b ∈ blks, ¬ hidden b) →
    pushCallParams tags mr base idx ps env blks = some (callEnv, callBlks, mr') →
    ∃ ms', pushCallParams tags ms base idx ps env blks = some (callEnv, callBlks, ms') ∧
      MemHide hidden ms' mr' ∧
      (∀ b ∈ callBlks, ¬ hidden b) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r)
  | _, [], _, _, _, _, _, _, _, hsim, hblks, hp => by
    cases hp; exact ⟨_, rfl, hsim, hblks, fun _ _ => rfl⟩
  | idx, (p, v) :: rest, env, blks, ms, mr, mr', callEnv, callBlks, hsim, hblks, hp => by
    unfold pushCallParams at hp ⊢
    dsimp only at hp ⊢
    split at hp
    · next hsz =>
      split at hp
      · next hal =>
        split at hp
        · next hba =>
          simp only [hsz, hal, hba, ↓reduceDIte]
          let sa := ms.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
            (base idx) (fun _ => .undef) hsz hal hba
          let ra := mr.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
            (base idx) (fun _ => .undef) hsz hal hba
          change (Sem.writeVal ra.2 ra.1 0 p.ty.stripConst v >>= fun m1 =>
            pushCallParams tags m1 base (idx + 1) rest ((p.name, ra.1, p.ty) :: env) (ra.1 :: blks)) =
            some (callEnv, callBlks, mr') at hp
          change ∃ ms', (Sem.writeVal sa.2 sa.1 0 p.ty.stripConst v >>= fun m1 =>
            pushCallParams tags m1 base (idx + 1) rest ((p.name, sa.1, p.ty) :: env) (sa.1 :: blks)) =
            some (callEnv, callBlks, ms') ∧ _
          obtain ⟨hbs, hbr, hnh, hsim1, _, hhid1⟩ := hsim.alloc hsz hal hba (ms' := sa.2) (mr' := ra.2) rfl rfl
          cases hwr : Sem.writeVal ra.2 ra.1 0 p.ty.stripConst v with
          | none => rw [hwr] at hp; cases hp
          | some mr2 =>
            rw [hwr] at hp; simp only [Option.bind_eq_bind, Option.bind_some] at hp
            have hbr' : ra.1 = sa.1 := hbr
            rw [hbr'] at hwr hp
            obtain ⟨ms2, hws, hsim2, _, hhid2⟩ := hsim1.writeVal_rev hnh hwr
            have hws' : Sem.writeVal sa.2 sa.1 0 p.ty.stripConst v = some ms2 := hws
            rw [hws']; simp only [Option.bind_eq_bind, Option.bind_some]
            have hblks1 : ∀ b ∈ sa.1 :: blks, ¬ hidden b := fun b hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hnh
              · exact hblks b hm'
            obtain ⟨ms', hps, hsim', hcb, hhid3⟩ :=
              MemHide.pushCallParams_rev (idx + 1) rest ((p.name, sa.1, p.ty) :: env) (sa.1 :: blks)
                hsim2 hblks1 hp
            exact ⟨ms', hps, hsim', hcb, fun r hr => (hhid3 r hr).trans ((hhid2 r hr).trans (hhid1 r hr))⟩
        · cases hp
      · cases hp
    · cases hp

/-- Backward lifting of `castVal`: if `castVal mr ty v = some cv_r` and `castVal m0 ty v = some _`
for some memory `m0` that ALSO has `m0.blocks r = none` for every `hidden r`, then `castVal ms ty v = some cv_r`. -/
theorem MemHide.castVal_rev {hidden : BlockId → Prop} {ms mr m0 : Mem}
    (h : MemHide hidden ms mr) (hm0 : ∀ r, hidden r → m0.blocks r = none)
    {ty : CTy} {v cv : Val}
    (hr : Sem.castVal mr ty v = some cv) (h0 : ∃ cv0, Sem.castVal m0 ty v = some cv0) :
    Sem.castVal ms ty v = some cv := by
  unfold Sem.castVal at hr h0 ⊢
  by_cases hvd : ty.unqual.isVoid = true
  · simp only [hvd, ↓reduceIte] at hr ⊢; exact hr
  · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hr h0 ⊢
    cases hik : ty.unqual.intKind? with
    | none => simp only [hik] at hr ⊢; exact hr
    | some k =>
      simp only [hik] at hr h0 ⊢
      cases v with
      | ptr pb poff =>
        by_cases hhid : hidden pb
        · obtain ⟨cv0, h0'⟩ := h0
          simp only [Mem.addrOf, hm0 pb hhid] at h0'
          cases h0'
        · simp only [Mem.addrOf, ← h.nonhidden pb hhid]
          exact hr
      | _ => exact hr

/-- Backward lifting of `writePlace` onto a non-hidden block `b`: given `writePlace` succeeds on
`mr` (yielding `mr'`) AND succeeds for some other memory `m0` that also hides `hidden` blocks,
it succeeds on `ms` yielding `ms'` with `MemHide hidden ms' mr'`. -/
theorem MemHide.writePlace_rev {hidden : BlockId → Prop} {ms mr mr' m0 : Mem}
    (h : MemHide hidden ms mr) (hm0 : ∀ r, hidden r → m0.blocks r = none)
    {tags : TypeEnv} {b : BlockId} {off : Int64} {ty : CTy} {rv res : ExprRes}
    (hnh : ¬ hidden b)
    (hr : Sem.writePlace tags mr b off ty rv = some (res, mr'))
    (h0 : ∃ r0 m0', Sem.writePlace tags m0 b off ty rv = some (r0, m0')) :
    ∃ ms', Sem.writePlace tags ms b off ty rv = some (res, ms') ∧
      MemHide hidden ms' mr' ∧
      (∀ r, r ≠ b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) := by
  unfold Sem.writePlace at hr h0 ⊢
  cases rv with
  | lval _ _ _ => cases hr
  | structVal bs sty =>
    by_cases hlen : (bs.length == sizeofTy tags ty) = true
    · simp only [hlen, ↓reduceIte, Option.map_eq_some_iff] at hr ⊢
      obtain ⟨m1, hw, hpair⟩ := hr; cases hpair
      obtain ⟨ms', hws, hrest⟩ := h.writeBytes_rev hnh hw
      exact ⟨ms', ⟨ms', hws, rfl⟩, hrest⟩
    · simp [hlen] at hr
  | rval v rty =>
    have hfinish : ∀ cv,
        (Sem.writeVal mr b off ty cv >>= fun m' => pure (ExprRes.rval cv ty, m')) = some (res, mr') →
        ∃ ms', (Sem.writeVal ms b off ty cv >>= fun m' => pure (ExprRes.rval cv ty, m')) = some (res, ms') ∧
          MemHide hidden ms' mr' ∧
          (∀ r, r ≠ b → mr'.blocks r = mr.blocks r) ∧
          (∀ r, hidden r → mr'.blocks r = mr.blocks r) := by
      intro cv h1
      cases hwr : Sem.writeVal mr b off ty cv with
      | none => rw [hwr] at h1; cases h1
      | some m1 =>
        rw [hwr] at h1; dsimp only [Option.bind, pure] at h1; cases h1
        obtain ⟨ms', hws, hrest⟩ := h.writeVal_rev hnh hwr
        exact ⟨ms', by rw [hws]; rfl, hrest⟩
    obtain ⟨r0, m0', h0'⟩ := h0
    cases hu : ty.unqual with
    | int _ | enumTy _ _ | ptr _ | fnPtr _ _ _ | bool | flt _ =>
      simp only [hu] at hr h0' ⊢
      cases hcr : Sem.castVal mr ty v with
      | none => rw [hcr] at hr; cases hr
      | some cv =>
        rw [hcr] at hr; simp only [Option.bind_eq_bind, Option.bind_some] at hr
        have hc0 : ∃ cv0, Sem.castVal m0 ty v = some cv0 := by
          cases hc : Sem.castVal m0 ty v with
          | none => rw [hc] at h0'; cases h0'
          | some cv0 => exact ⟨cv0, rfl⟩
        rw [h.castVal_rev hm0 hcr hc0]; simp only [Option.bind_eq_bind, Option.bind_some]
        exact hfinish cv hr
    | bitField base w _ =>
      simp only [hu] at hr ⊢
      cases hbf : (integerForStore? base v).bind fun (_, iv) => bitFieldVal base w (bitFieldBits base w iv) with
      | none => rw [hbf] at hr; cases hr
      | some cv =>
        rw [hbf] at hr; simp only [Option.bind_eq_bind, Option.bind_some] at hr ⊢
        exact hfinish cv hr
    | _ =>
      simp only [hu] at hr ⊢
      exact hfinish v hr

/-! ## 3. Single-Step and Multi-Step Backward Simulation (`π = id`) -/

/-- State pairing for `π = id` hidden-block masking. -/
inductive RunStateHide (hidden : BlockId → Prop) : RunState → RunState → Prop where
  | running {ctrl env blks ms mr os_s os_r k}
      (hsim : MemHide hidden ms mr)
      (hblks : ∀ b ∈ blks, ¬ hidden b) (hk : ContBlksVis hidden .id k) :
      RunStateHide hidden (.running ctrl env blks ms os_s k) (.running ctrl env blks mr os_r k)
  | returned {v ms mr os_s os_r}
      (hsim : MemHide hidden ms mr) :
      RunStateHide hidden (.returned v ms os_s) (.returned v mr os_r)

/-- Visibility of stack blocks in `k` is preserved by every deterministic step. -/
private theorem contBlksVis_unwindBreak {hidden : BlockId → Prop}
    {m m' : Mem} {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    (hblks : ∀ b ∈ blks, ¬ hidden b) (hk : ContBlksVis hidden .id k)
    (h : Sem.unwindBreak m env blks k = some (env', blks', m', k')) :
    (∀ b ∈ blks', ¬ hidden b) ∧ ContBlksVis hidden .id k' := by
  induction k generalizing m env blks with
  | stmts _ rest ih => exact ih hblks hk h
  | blockEnd _ sb rest ih => exact ih hk.1 hk.2 h
  | loop _ _ _ _ rest => cases h; exact ⟨hblks, hk⟩
  | switchCont rest => cases h; exact ⟨hblks, hk⟩
  | stop _ => cases h
  | callFrame _ _ _ _ _ _ _ => cases h

private theorem contBlksVis_unwindContinue {hidden : BlockId → Prop}
    {m m' : Mem} {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    (hblks : ∀ b ∈ blks, ¬ hidden b) (hk : ContBlksVis hidden .id k)
    (h : Sem.unwindContinue m env blks k = some (c?, stp?, body, isDo, env', blks', m', k')) :
    (∀ b ∈ blks', ¬ hidden b) ∧ ContBlksVis hidden .id k' := by
  induction k generalizing m env blks with
  | stmts _ rest ih => exact ih hblks hk h
  | switchCont rest ih => exact ih hblks hk h
  | blockEnd _ sb rest ih => exact ih hk.1 hk.2 h
  | loop _ _ _ _ rest => cases h; exact ⟨hblks, hk⟩
  | stop _ => cases h
  | callFrame _ _ _ _ _ _ _ => cases h

private theorem contBlksVis_unwindReturn {hidden : BlockId → Prop}
    {m m' : Mem} {blks rb : List BlockId} {k rk : Cont} {re : Env} {rt : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx}
    (hk : ContBlksVis hidden .id k)
    (h : Sem.unwindReturn m blks k = some (re, rb, rt, m', fs, ctx, rk)) :
    (∀ b ∈ rb, ¬ hidden b) ∧ ContBlksVis hidden .id rk := by
  induction k generalizing m blks with
  | stop _ => cases h
  | stmts _ rest ih | loop _ _ _ _ rest ih | switchCont rest ih => exact ih hk h
  | blockEnd _ sb rest ih => exact ih hk.2 h
  | callFrame _ _ _ _ _ _ _ => cases h; exact ⟨hk.1, hk.2⟩

mutual
private theorem contBlksVis_findInStmts {hidden : BlockId → Prop}
    (lbl : String) (env : Env) (blks : List BlockId) (k : Cont)
    (hblks : ∀ b ∈ blks, ¬ hidden b) (hk : ContBlksVis hidden .id k) :
    ∀ (ss : List CStmt) {s' e' b' k'},
    findInStmts lbl env blks k ss = some (s', e', b', k') →
    (∀ b ∈ b', ¬ hidden b) ∧ ContBlksVis hidden .id k'
  | [], _, _, _, _, h => by cases h
  | hd :: tl, s', e', b', k', h => by
    have hk' : ContBlksVis hidden .id (if tl.isEmpty then k else .stmts tl k) := by
      cases tl <;> exact hk
    change (match findInStmt lbl env blks hd (if tl.isEmpty then k else .stmts tl k) with
      | some res => some res | none => findInStmts lbl env blks k tl) = some (s', e', b', k') at h
    cases hf : findInStmt lbl env blks hd (if tl.isEmpty then k else .stmts tl k) with
    | some res =>
      rw [hf, Option.some.injEq] at h; subst h
      exact contBlksVis_findInStmt lbl env blks (if tl.isEmpty then k else .stmts tl k) hblks hk' hd hf
    | none =>
      rw [hf] at h
      exact contBlksVis_findInStmts lbl env blks k hblks hk tl h

private theorem contBlksVis_findInStmt {hidden : BlockId → Prop}
    (lbl : String) (env : Env) (blks : List BlockId) (k : Cont)
    (hblks : ∀ b ∈ blks, ¬ hidden b) (hk : ContBlksVis hidden .id k) :
    ∀ (s : CStmt) {s' e' b' k'},
    findInStmt lbl env blks s k = some (s', e', b', k') →
    (∀ b ∈ b', ¬ hidden b) ∧ ContBlksVis hidden .id k'
  | .labelStmt l body, s', e', b', k', h => by
    change (if l == lbl then some (body, env, blks, k) else findInStmt lbl env blks body k) = some _ at h
    by_cases hl : (l == lbl) = true
    · simp only [hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl, rfl⟩; exact ⟨hblks, hk⟩
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      exact contBlksVis_findInStmt lbl env blks k hblks hk body h
  | .block ss, s', e', b', k', h =>
    contBlksVis_findInStmts lbl env [] (.blockEnd env blks k)
      (fun _ hm => by cases hm) ⟨hblks, hk⟩ ss h
  | .ifStmt c t f?, s', e', b', k', h => by
    rw [findInStmt_ifStmt] at h
    cases hf : findInStmt lbl env blks t k with
    | some res =>
      rw [hf, Option.some.injEq] at h; subst h
      exact contBlksVis_findInStmt lbl env blks k hblks hk t hf
    | none =>
      rw [hf] at h
      cases f? with
      | none => cases h
      | some f => exact contBlksVis_findInStmt lbl env blks k hblks hk f h
  | .whileStmt c body, s', e', b', k', h =>
    contBlksVis_findInStmt lbl env blks (.loop (some c) none body false k) hblks hk body h
  | .doWhileStmt body c, s', e', b', k', h =>
    contBlksVis_findInStmt lbl env blks (.loop (some c) none body true k) hblks hk body h
  | .forStmt _ c? stp? body, s', e', b', k', h =>
    contBlksVis_findInStmt lbl env blks (.loop c? stp? body false k) hblks hk body h
  | .switchStmt _ body, s', e', b', k', h =>
    contBlksVis_findInStmt lbl env blks (.switchCont k) hblks hk body h
  | .caseStmt _ body, s', e', b', k', h =>
    contBlksVis_findInStmt lbl env blks k hblks hk body h
  | .defaultStmt body, s', e', b', k', h =>
    contBlksVis_findInStmt lbl env blks k hblks hk body h
  | .nop, _, _, _, _, h | .expr _, _, _, _, _, h | .decl _, _, _, _, _, h | .decls _, _, _, _, _, h
  | .breakStmt, _, _, _, _, h | .continueStmt, _, _, _, _, h | .returnStmt _, _, _, _, _, h
  | .gotoStmt _, _, _, _, _, h | .fallthrough, _, _, _, _, h | .asmStmt .., _, _, _, _, h => by cases h
end

private theorem contBlksVis_gotoInCont {hidden : BlockId → Prop}
    {lbl : String} {m m' : Mem} {env env' : Env} {blks blks' : List BlockId}
    {k k' : Cont} {s' : CStmt}
    (hblks : ∀ b ∈ blks, ¬ hidden b) (hk : ContBlksVis hidden .id k)
    (h : Sem.gotoInCont lbl m env blks k = some (s', env', blks', m', k')) :
    (∀ b ∈ blks', ¬ hidden b) ∧ ContBlksVis hidden .id k' := by
  induction k generalizing m env blks with
  | stop _ => cases h
  | stmts ss rest ih =>
    dsimp only [Sem.gotoInCont] at h
    cases hf : findInStmts lbl env blks rest ss with
    | some res =>
      rw [hf, Option.some.injEq] at h; rcases res with ⟨s1, e1, b1, k1⟩; cases h
      exact contBlksVis_findInStmts lbl env blks rest hblks hk ss hf
    | none => rw [hf] at h; exact ih hblks hk h
  | blockEnd se sb rest ih => exact ih hk.1 hk.2 h
  | loop c? stp? body isDo rest ih =>
    dsimp only [Sem.gotoInCont] at h
    cases hf : findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some res =>
      rw [hf, Option.some.injEq] at h; rcases res with ⟨s1, e1, b1, k1⟩; cases h
      exact contBlksVis_findInStmt lbl env blks (.loop c? stp? body isDo rest) hblks hk body hf
    | none => rw [hf] at h; exact ih hblks hk h
  | switchCont rest ih => exact ih hblks hk h
  | callFrame re rb rt fnBody fs ctx rest =>
    dsimp only [Sem.gotoInCont] at h
    cases hf : findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | some res =>
      rw [hf, Option.some.injEq] at h; rcases res with ⟨s1, e1, b1, k1⟩; cases h
      exact contBlksVis_findInStmt lbl env blks (.callFrame re rb rt fnBody fs ctx rest) hblks hk fnBody hf
    | none => rw [hf] at h; cases h

/-- `stepDet` preserves `∀ b ∈ blks, ¬ hidden b` and `ContBlksVis hidden .id k` when transitioning
to another running state. -/
private theorem stepDet_preserves_vis {prog : Prog} {cfg : PointerConfig}
    {hidden : BlockId → Prop}
    {ctrl ctrl' : Control} {env env' : Env} {blks blks' : List BlockId}
    {m m' : Mem} {os os' : OSState} {k k' : Cont}
    (hblks : ∀ b ∈ blks, ¬ hidden b) (hk : ContBlksVis hidden .id k)
    (hd : stepDet prog cfg (.running ctrl env blks m os k) =
      some (.next (.running ctrl' env' blks' m' os' k'))) :
    (∀ b ∈ blks', ¬ hidden b) ∧ ContBlksVis hidden .id k' := by
  have hloop : ∀ c? stp? body isDo e bs m1 o1 k1,
      (∀ b ∈ bs, ¬ hidden b) → ContBlksVis hidden .id k1 →
      loopNext c? stp? body isDo e bs m1 o1 k1 = .running ctrl' env' blks' m' os' k' →
      (∀ b ∈ blks', ¬ hidden b) ∧ ContBlksVis hidden .id k' := by
    intro c? stp? body isDo e bs m1 o1 k1 hbs hk1 hl
    cases isDo <;> cases stp? <;> cases c? <;> (cases hl; exact ⟨hbs, hk1⟩)
  cases ctrl with
  | expr es ctx mods =>
    cases es with
    | eval w e fs =>
      cases w with
      | lval =>
        unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
        obtain ⟨⟨_, _, _⟩, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
      | rval =>
        cases e with
        | strLit _ => cases hd
        | _ =>
          unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
          obtain ⟨⟨_, _, _⟩, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
    | ret rv fs =>
      cases fs with
      | nil =>
        cases ctx with
        | discard => cases rv with | rval v _ => cases v <;> (cases hd; exact ⟨hblks, hk⟩) | _ => cases hd; exact ⟨hblks, hk⟩
        | varInit _ _ => cases rv with | rval v _ => cases v <;> cases hd | _ => cases hd
        | returnVal =>
          cases rv with
          | lval _ _ _ => unfold stepDet at hd; simp at hd
          | structVal bs _ =>
            unfold stepDet at hd
            cases hsu : k.topRetTy.unqual with
            | structTy _ | unionTy _ | anonStruct _ | anonUnion _ =>
              simp only [hsu] at hd
              split at hd
              · simp only [Option.some.injEq, DetStep.next.injEq] at hd
                cases hu : Sem.unwindReturn m blks k with
                | none => rw [hu] at hd; cases hd
                | some res =>
                  rcases res with ⟨re, rb, rt, m1, fs1, rctx, rk⟩
                  rw [hu] at hd; cases hd
                  exact contBlksVis_unwindReturn hk hu
              · cases hd
            | _ => simp [hsu] at hd
          | rval v ty =>
            unfold stepDet at hd
            by_cases hvd : k.topRetTy.isVoid = true
            · simp only [hvd, ↓reduceIte, Option.some.injEq, DetStep.next.injEq] at hd
              cases hu : Sem.unwindReturn m blks k with
              | none => rw [hu] at hd; cases hd
              | some res =>
                rcases res with ⟨re, rb, rt, m1, fs1, rctx, rk⟩
                rw [hu] at hd; cases hd
                exact contBlksVis_unwindReturn hk hu
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd
              obtain ⟨cv, _, hEq⟩ := hd
              have hEq' := DetStep.next.inj hEq
              cases hu : Sem.unwindReturn m blks k with
              | none => rw [hu] at hEq'; cases hEq'
              | some res =>
                rcases res with ⟨re, rb, rt, m1, fs1, rctx, rk⟩
                rw [hu] at hEq'; cases hEq'
                exact contBlksVis_unwindReturn hk hu
        | branch _ _ =>
          cases rv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨_, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
        | whileCond _ _ | doWhileCond _ _ | forCond _ _ _ =>
          cases rv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨b, _, hEq⟩ := hd; cases b <;> (cases hEq; exact ⟨hblks, hk⟩)
        | forStep c? _ _ =>
          cases c? <;> (cases rv <;> (try cases ‹Val›) <;> (cases hd; exact ⟨hblks, hk⟩))
        | switchScrut body =>
          cases rv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨⟨_, iv⟩, _, hEq⟩ := hd
          cases hsw : findSwitchTarget iv body <;> (rw [hsw] at hEq; cases hEq; exact ⟨hblks, hk⟩)
      | cons f rest =>
        cases f with
        | callFnF args =>
          cases args with
          | nil =>
            cases rv with
            | rval v _ => cases v with | fnPtr _ => cases hd | _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
            | _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
          | cons a tl =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨_, _, _⟩, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
        | callArgF _ _ _ todo =>
          cases todo with
          | nil =>
            cases rv with
            | rval v _ => cases v <;> cases hd
            | _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
          | cons a tl =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨_, _, _⟩, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
        | derefF w =>
          cases w with
          | lval =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨_, _, _⟩, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
          | rval =>
            cases rv with
            | rval v pty =>
              cases v with
              | ptr b off =>
                unfold stepDet at hd; dsimp only at hd
                cases hp : Sem.stepExprPure prog cfg env m mods (.ret (.rval (.ptr b off) pty) (.derefF .rval :: rest)) with
                | none =>
                  rw [hp] at hd; simp only [Option.map_eq_some_iff] at hd
                  obtain ⟨⟨_, _⟩, _, hEq⟩ := hd; cases hEq
                | some pr =>
                  rcases pr with ⟨_, _, _⟩; rw [hp] at hd; cases hd; exact ⟨hblks, hk⟩
              | _ =>
                unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
                obtain ⟨⟨_, _, _⟩, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
            | _ =>
              unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
              obtain ⟨⟨_, _, _⟩, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
        | _ =>
          rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
          simp only [Option.map_eq_some_iff] at hd
          obtain ⟨⟨_, _, _⟩, _, hEq⟩ := hd; cases hEq; exact ⟨hblks, hk⟩
  | stmt st =>
    cases st with
    | nop =>
      cases k with
      | stmts ss rest => cases ss <;> (cases hd; exact ⟨hblks, hk⟩)
      | switchCont rest => cases hd; exact ⟨hblks, hk⟩
      | blockEnd _ sb rest => cases hd; exact ⟨hk.1, hk.2⟩
      | loop c? stp? body isDo rest =>
        have hEq : loopNext c? stp? body isDo env blks m os rest = .running ctrl' env' blks' m' os' k' :=
          DetStep.next.inj (Option.some.inj hd)
        exact hloop c? stp? body isDo env blks m os rest hblks hk hEq
      | stop _ => cases hd
      | callFrame _ rb _ _ _ _ rest => cases hd; exact ⟨hk.1, hk.2⟩
    | fallthrough | expr _ | decl _ | ifStmt _ _ _ | whileStmt _ _ | doWhileStmt _ _
    | switchStmt _ _ | caseStmt _ _ | defaultStmt _ | labelStmt _ _ =>
      cases hd; exact ⟨hblks, hk⟩
    | asmStmt _ _ _ _ => cases hd
    | decls ds =>
      cases ds with
      | nil => cases hd; exact ⟨hblks, hk⟩
      | cons d rest =>
        unfold stepDet at hd
        by_cases hst : d.isStatic = true
        · simp only [hst, ↓reduceIte] at hd; cases hd; exact ⟨hblks, hk⟩
        · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hd
          cases hi : d.init? with
          | none => rw [hi] at hd; cases hd
          | some iv =>
            cases iv with
            | expr _ => rw [hi] at hd; cases hd; exact ⟨hblks, hk⟩
            | list _ | field _ _ | intSeq _ _ => rw [hi] at hd; cases hd; exact ⟨hblks, hk⟩
    | block ss =>
      cases ss with
      | nil => cases hd; exact ⟨hblks, hk⟩
      | cons hdS tl =>
        cases tl with
        | nil =>
          cases hd
          exact ⟨(fun _ hm => by cases hm), show ContBlksVis hidden .id (.blockEnd env blks k) from ⟨hblks, hk⟩⟩
        | cons _ _ =>
          cases hd
          exact ⟨(fun _ hm => by cases hm), show ContBlksVis hidden .id (.stmts _ (.blockEnd env blks k)) from ⟨hblks, hk⟩⟩
    | forStmt init? c? _ _ =>
      cases init? <;> cases c? <;> (cases hd; exact ⟨hblks, hk⟩)
    | breakStmt =>
      unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨_, _, _, _⟩, hu, hEq⟩ := hd; cases hEq
      exact contBlksVis_unwindBreak hblks hk hu
    | continueStmt =>
      unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨c?, stp?, body, isDo, e', b', m1, k1⟩, hu, hEq⟩ := hd
      have hEq' : loopNext c? stp? body isDo e' b' m1 os k1 = .running ctrl' env' blks' m' os' k' :=
        DetStep.next.inj hEq
      obtain ⟨hb1, hk1⟩ := contBlksVis_unwindContinue hblks hk hu
      exact hloop c? stp? body isDo e' b' m1 os k1 hb1 hk1 hEq'
    | gotoStmt lbl =>
      unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨_, _, _, _, _⟩, hg, hEq⟩ := hd; cases hEq
      exact contBlksVis_gotoInCont hblks hk hg
    | returnStmt e? =>
      cases e? with
      | some _ => cases hd; exact ⟨hblks, hk⟩
      | none =>
        unfold stepDet at hd
        by_cases hvd : k.topRetTy.isVoid = true
        · simp only [hvd, ↓reduceIte, Option.some.injEq, DetStep.next.injEq] at hd
          cases hu : Sem.unwindReturn m blks k with
          | none => rw [hu] at hd; cases hd
          | some res =>
            rcases res with ⟨re, rb, rt, m1, fs1, rctx, rk⟩
            rw [hu] at hd; cases hd
            exact contBlksVis_unwindReturn hk hu
        · simp [hvd] at hd

private theorem contBlksVis_false (k : Cont) : ContBlksVis (fun _ => False) .id k := by
  induction k with
  | stop _ => trivial
  | stmts _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih
  | blockEnd _ _ _ ih | callFrame _ _ _ _ _ _ _ ih => exact ⟨fun _ _ h => h, ih⟩

private theorem memSim_id_false (m : Mem) : MemSim .id (fun _ => False) m m where
  nonhidden := fun b _ => by cases h : m.blocks b <;> simp [h, mapBlock_id]
  hidden_none := fun _ h => h.elim
  lt_next := fun _ h => h
  hidden_lt := fun _ h => h.elim

private theorem stepDet_nextBlock_running {prog : Prog} {cfg : PointerConfig}
    (hnoZero : cfg.allowAddZeroAny = false) (hnoUndef : cfg.allowUndefUIntRead = false)
    {ctrl ctrl' : Control} {env env' : Env} {blks blks' : List BlockId}
    {m m' : Mem} {os os' : OSState} {k k' : Cont}
    (hd : stepDet prog cfg (.running ctrl env blks m os k) =
      some (.next (.running ctrl' env' blks' m' os' k'))) :
    m'.nextBlock = m.nextBlock := by
  have hpost := stepDet_sim hnoZero hnoUndef (os_r := os) (memSim_id_false m)
    (fun _ _ h => h) (contBlksVis_false k) hd
  simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id] at hpost
  obtain ⟨_, mr', hdr', _, _, hnxt⟩ := hpost
  rw [hd] at hdr'; cases hdr'; exact hnxt

private theorem stepDet_nextBlock_returned {prog : Prog} {cfg : PointerConfig}
    (hnoZero : cfg.allowAddZeroAny = false) (hnoUndef : cfg.allowUndefUIntRead = false)
    {ctrl : Control} {env : Env} {blks : List BlockId}
    {m m' : Mem} {os os' : OSState} {k : Cont} {v : Val}
    (hd : stepDet prog cfg (.running ctrl env blks m os k) =
      some (.next (.returned v m' os'))) :
    m'.nextBlock = m.nextBlock := by
  have hpost := stepDet_sim hnoZero hnoUndef (os_r := os) (memSim_id_false m)
    (fun _ _ h => h) (contBlksVis_false k) hd
  simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id, mapVal_id] at hpost
  obtain ⟨_, mr', hdr', _, _, hnxt⟩ := hpost
  rw [hd] at hdr'; cases hdr'; exact hnxt

/-- Helper: `stepDet` on a safe running shadow state always succeeds with some `ds`. -/
private theorem safe_stepDet_some {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {ctrl : Control} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hsafe : Safe prog cfg ext (.running ctrl env blks m os k)) :
    ∃ ds, stepDet prog cfg (.running ctrl env blks m os k) = some ds := by
  cases hd : stepDet prog cfg (.running ctrl env blks m os k) with
  | some ds => exact ⟨ds, rfl⟩
  | none =>
    exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.det_ub hd)))

private theorem map_val_id (xs : List Val) : xs.map (mapVal .id) = xs := by
  induction xs with | nil => rfl | cons hd tl ih => simp [ih]

private theorem map_argVals_id (xs : List (Val × CTy)) :
    (xs.map fun (v, t) => (mapVal .id v, t)) = xs := by
  induction xs with | nil => rfl | cons hd tl _ => rcases hd with ⟨v, t⟩; simp

def RunStateInv (Inv : Mem → OSState → Prop) : RunState → Prop
  | .running _ _ _ m os _ => Inv m os
  | .returned _ m os => Inv m os
  | .ub => False

/-- Single-step backward simulation under identity-permutation hidden-block masking.
Any real step `Step prog cfg ext_r sr sr'` from a state paired with a `Safe` shadow state `ss`
is UB-free, matches a shadow step `Step prog cfg ext_s ss ss'`, preserves `RunStateHide`, and
maintains an invariant `Inv` on the real memory/OS state (automatically preserved on non-ext steps
whenever `Inv` depends only on hidden blocks and `os_r`). -/
theorem step_sim_id {prog : Prog} {cfg : PointerConfig}
    (hnoZero : cfg.allowAddZeroAny = false) (hnoUndef : cfg.allowUndefUIntRead = false)
    {ext_s ext_r : ExtHandler} {hidden : BlockId → Prop}
    {Inv : Mem → OSState → Prop}
    (hInvFrame : ∀ m m' os, (∀ r, hidden r → m'.blocks r = m.blocks r) → Inv m os → Inv m' os)
    (hExt : ∀ ms mr os_s os_r sym coerced out_r,
      MemHide hidden ms mr → Inv mr os_r →
      ext_r sym coerced mr os_r out_r →
      match out_r with
      | .ub => ext_s sym coerced ms os_s .ub
      | .ok ret mr' os_r' =>
          ext_s sym coerced ms os_s .ub ∨
          ∃ ms' os_s',
            ext_s sym coerced ms os_s (.ok ret ms' os_s') ∧
            MemHide hidden ms' mr' ∧ Inv mr' os_r')
    {ss sr sr' : RunState}
    (hsafe : Safe prog cfg ext_s ss)
    (hrel : RunStateHide hidden ss sr)
    (hInv : RunStateInv Inv sr)
    (hstep : Step prog cfg ext_r sr sr') :
    ∃ ss', Step prog cfg ext_s ss ss' ∧ RunStateHide hidden ss' sr' ∧
      RunStateInv Inv sr' := by
  cases hrel with
  | returned hsim =>
    cases hstep <;> contradiction
  | @running ctrl env blks ms mr os_s os_r k hsim hblks hk =>
    obtain ⟨ds, hds⟩ := safe_stepDet_some hsafe
    have hpost := stepDet_sim hnoZero hnoUndef (os_r := os_r) hsim.toMemSim hblks hk hds
    have hsim_step_r : ∀ ds_r, stepDet prog cfg (.running ctrl env blks mr os_r k) = some ds_r →
        match ds with
        | .next (.running ctrl' env' blks' ms' os_s' k') =>
            ∃ mr', ds_r = .next (.running ctrl' env' blks' mr' os_r k') ∧
              MemHide hidden ms' mr' ∧ (∀ r, hidden r → mr'.blocks r = mr.blocks r)
        | .next (.returned v ms' os_s') =>
            ∃ mr', ds_r = .next (.returned v mr' os_r) ∧
              MemHide hidden ms' mr' ∧ (∀ r, hidden r → mr'.blocks r = mr.blocks r)
        | .next .ub => False
        | .allocStr str fs ctx mods _ _ _ _ _ =>
            ds_r = .allocStr str fs ctx mods env blks mr os_r k
        | .allocLocal d init? rest _ _ _ _ _ =>
            ds_r = .allocLocal d init? rest env blks mr os_r k
        | .callFn sym fnTy argVals fs ctx _ _ _ _ _ =>
            ds_r = .callFn sym fnTy argVals fs ctx env blks mr os_r k
        | .readUndefInt _ _ _ _ _ _ _ _ _ _ => False := by
      intro ds_r hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running ctrl' env' blks' ms' os_s' k' =>
          simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id] at hpost
          obtain ⟨hos, mr', hdr', hsim', hhid', hnxt'⟩ := hpost
          rw [hdr', Option.some.injEq] at hdr
          have hms_nxt : ms'.nextBlock = ms.nextBlock := stepDet_nextBlock_running hnoZero hnoUndef hds
          exact ⟨mr', hdr.symm, MemHide.ofMemSim hsim' (hms_nxt.trans (hsim.nextBlock_eq.trans hnxt'.symm)), hhid'⟩
        | returned v ms' os_s' =>
          simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id, mapVal_id] at hpost
          obtain ⟨hos, mr', hdr', hsim', hhid', hnxt'⟩ := hpost
          rw [hdr', Option.some.injEq] at hdr
          have hms_nxt : ms'.nextBlock = ms.nextBlock := stepDet_nextBlock_returned hnoZero hnoUndef hds
          exact ⟨mr', hdr.symm, MemHide.ofMemSim hsim' (hms_nxt.trans (hsim.nextBlock_eq.trans hnxt'.symm)), hhid'⟩
        | ub => exact False.elim hpost
      | allocStr str fs ctx mods _ _ _ _ _ =>
        simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id,
          mapExprFrame_id_list, mapModSet_id] at hpost
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hdr'⟩ := hpost
        rw [hdr', Option.some.injEq] at hdr; exact hdr.symm
      | allocLocal d init? rest _ _ _ _ _ =>
        simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id] at hpost
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hdr'⟩ := hpost
        have hmi : init?.map (mapExprRes .id) = init? := by cases init? <;> simp
        rw [hmi] at hdr'; rw [hdr', Option.some.injEq] at hdr; exact hdr.symm
      | callFn sym fnTy argVals fs ctx _ _ _ _ _ =>
        simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id,
          mapExprFrame_id_list] at hpost
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hdr'⟩ := hpost
        have hma : (argVals.map fun (v, ty) => (mapVal .id v, ty)) = argVals := by
          induction argVals with | nil => rfl | cons hd tl _ => rcases hd with ⟨v, ty⟩; simp
        rw [hma] at hdr'; rw [hdr', Option.some.injEq] at hdr; exact hdr.symm
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hpost
    cases hstep with
    | det hdr =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running ctrl' env' blks' ms' os_s' k' =>
          obtain ⟨mr', hEq, hsim', hhid'⟩ := hsr; cases hEq
          obtain ⟨hb', hk'⟩ := stepDet_preserves_vis hblks hk hds
          exact ⟨_, Step.det hds, RunStateHide.running hsim' hb' hk', hInvFrame mr mr' os_r hhid' hInv⟩
        | returned v ms' os_s' =>
          obtain ⟨mr', hEq, hsim', hhid'⟩ := hsr; cases hEq
          exact ⟨_, Step.det hds, RunStateHide.returned hsim', hInvFrame mr mr' os_r hhid' hInv⟩
        | ub => exact False.elim hsr
      | allocStr _ _ _ _ _ _ _ _ _ | allocLocal _ _ _ _ _ _ _ _ | callFn _ _ _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr
    | det_ub hdr =>
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ =>
          simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id] at hpost
          obtain ⟨_, _, hdr', _⟩ := hpost; rw [hdr'] at hdr; cases hdr
        | returned _ _ _ =>
          simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id, mapVal_id] at hpost
          obtain ⟨_, _, hdr', _⟩ := hpost; rw [hdr'] at hdr; cases hdr
        | ub => exact False.elim hpost
      | allocStr _ _ _ _ _ _ _ _ _ | allocLocal _ _ _ _ _ _ _ _ | callFn _ _ _ _ _ _ _ _ _ _ =>
        simp only [StepDetSimPost, mapControl_id, mapEnv_id, mapBlockId_id_list, mapCont_id] at hpost
        obtain ⟨_, _, _, _, _, hdr'⟩ := hpost; rw [hdr'] at hdr; cases hdr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hpost
    | readUndefInt hdr _ =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ | returned _ _ _ => obtain ⟨_, hEq, _⟩ := hsr; cases hEq
        | ub => exact False.elim hsr
      | allocStr _ _ _ _ _ _ _ _ _ | allocLocal _ _ _ _ _ _ _ _ | callFn _ _ _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr
    | @strLit _ str fs ctx mods env_r blks_r base mr_r mr' br os_r' k_r hdr hsz halloc =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ | returned _ _ _ => obtain ⟨_, hEq, _⟩ := hsr; cases hEq
        | ub => exact False.elim hsr
      | allocStr str_s fs_s ctx_s mods_s env_s blks_s ms_s os_s' k_s =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hpost
        cases hsr
        let sa := ms_s.alloc (str.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
        obtain ⟨hbs, hbr, hnh, hsim', _, hhid'⟩ :=
          hsim.alloc hsz (by decide) (Nat.mod_one _) (ms' := sa.2) (mr' := mr') rfl halloc
        rw [hbr]
        exact ⟨_, Step.strLit hds hsz rfl, RunStateHide.running hsim' hblks hk,
          hInvFrame mr mr' os_r hhid' hInv⟩
      | allocLocal _ _ _ _ _ _ _ _ | callFn _ _ _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr
    | @localDecl _ d init?_r rest env_r blks_r base mr_r mr1 mr2 br os_r' k_r hdr hsz hal hba halloc hwr_r =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ | returned _ _ _ => obtain ⟨_, hEq, _⟩ := hsr; cases hEq
        | ub => exact False.elim hsr
      | allocLocal d_s init?_s rest_s env_s blks_s ms_s os_s' k_s =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hpost
        cases hsr
        let sa := ms_s.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
          .rw .stack base (fun _ => .undef) hsz hal hba
        obtain ⟨hbs, hbr, hnh, hsim1, _, hhid1⟩ :=
          hsim.alloc hsz hal hba (ms' := sa.2) (mr' := mr1) rfl halloc
        rw [hbr] at hwr_r ⊢
        have hblks' : ∀ b ∈ sa.1 :: blks_r, ¬ hidden b := fun b hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hnh
          · exact hblks b hm'
        cases init?_r with
        | none =>
          dsimp only at hwr_r; subst hwr_r
          exact ⟨_, Step.localDecl hds hsz hal hba rfl rfl,
            RunStateHide.running hsim1 hblks' hk, hInvFrame mr mr2 os_r hhid1 hInv⟩
        | some rv =>
          obtain ⟨res_r, hwr_r'⟩ := hwr_r
          -- Shadow state cannot take `localDecl_ub`, so some `base0` succeeds on `ms_s`:
          have hnot_ub : ¬ (∀ base0 m10 bid0 m20 hsz0 hal0 hba0,
              ms_s.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
                .rw .stack base0 (fun _ => .undef) hsz0 hal0 hba0 = (bid0, m10) →
              ¬ ∃ r0, writePlace prog.tags m10 bid0 0 d.ty.stripConst rv = some (r0, m20)) := fun hbad =>
            absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.localDecl_ub hds hbad)))
          have hex0 : ∃ base0 m10 bid0 m20 hsz0 hal0 hba0,
              ms_s.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
                .rw .stack base0 (fun _ => .undef) hsz0 hal0 hba0 = (bid0, m10) ∧
              ∃ r0, writePlace prog.tags m10 bid0 0 d.ty.stripConst rv = some (r0, m20) := by
            exact Classical.byContradiction fun hne => hnot_ub fun base0 m10 bid0 m20 hsz0 hal0 hba0 ha hw =>
              hne ⟨base0, m10, bid0, m20, hsz0, hal0, hba0, ha, hw⟩
          obtain ⟨base0, m10, bid0, m20, hsz0, hal0, hba0, ha0, r0, hw0⟩ := hex0
          have hbid0 : bid0 = ms_s.nextBlock := (congrArg Prod.fst ha0).symm
          have hm10_hid : ∀ r, hidden r → m10.blocks r = none := by
            intro r hr
            have hm10_eq : m10 = (ms_s.alloc _ _ .rw .stack base0 (fun _ => .undef) hsz0 hal0 hba0).2 :=
              (congrArg Prod.snd ha0).symm
            rw [hm10_eq, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (fun hEq => hnh (hbs ▸ hEq ▸ hr))]
            exact hsim.hidden_none r hr
          obtain ⟨ms2, hws, hsim2, _, hhid2⟩ :=
            hsim1.writePlace_rev hm10_hid hnh hwr_r' ⟨r0, m20, hbid0 ▸ hw0⟩
          exact ⟨_, Step.localDecl hds hsz hal hba rfl ⟨res_r, hws⟩,
            RunStateHide.running hsim2 hblks' hk,
            hInvFrame mr mr2 os_r (fun r hr => (hhid2 r hr).trans (hhid1 r hr)) hInv⟩
      | allocStr _ _ _ _ _ _ _ _ _ | callFn _ _ _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr
    | @localDecl_ub _ d init?_r rest env_r blks_r mr_r os_r' k_r hdr hbad_r =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ | returned _ _ _ => obtain ⟨_, hEq, _⟩ := hsr; cases hEq
        | ub => exact False.elim hsr
      | allocLocal d_s init?_s rest_s env_s blks_s ms_s os_s' k_s =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hpost
        cases hsr
        exfalso
        refine absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.localDecl_ub hds ?_)))
        intro base0 m10 bid0 m20 hsz0 hal0 hba0 ha0 hw0
        let ra := mr.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
          .rw .stack base0 (fun _ => .undef) hsz0 hal0 hba0
        obtain ⟨hbs, hbr, hnh, hsim1, _, _⟩ := hsim.alloc hsz0 hal0 hba0 (mr' := ra.2) ha0 rfl
        cases init?_r with
        | none =>
          exact hbad_r base0 ra.2 ra.1 ra.2 hsz0 hal0 hba0 rfl rfl
        | some rv =>
          obtain ⟨r0, hw0'⟩ := hw0
          obtain ⟨mr2, hwr, _⟩ := hsim1.toMemSim.writePlace hw0'
          simp only [BlockPerm.id_apply, mapExprRes_id] at hwr
          have hbr' : ra.1 = bid0 := hbr
          exact hbad_r base0 ra.2 ra.1 mr2 hsz0 hal0 hba0 rfl ⟨r0, hbr'.symm ▸ hwr⟩
      | allocStr _ _ _ _ _ _ _ _ _ | callFn _ _ _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr
    | @call_internal _ sym fnTy fn argVals_r coerced_r fs ctx env_r callEnv_r blks_r callBlks_r base mr_r mr' os_r' k_r hdr hfn hcoerce_r hpush_r =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ | returned _ _ _ => obtain ⟨_, hEq, _⟩ := hsr; cases hEq
        | ub => exact False.elim hsr
      | callFn sym_s fnTy_s argVals_s fs_s ctx_s env_s blks_s ms_s os_s' k_s =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hpost
        cases hsr
        cases hcs : Sem.coerceCallArgs ms_s (fn.params.map (·.ty)) fn.variadic argVals_r with
        | none =>
          exfalso
          exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _)
            (Step.call_internal_ub hds hfn fun _ _ _ _ _ hc => by rw [hcs] at hc; cases hc)))
        | some coerced_s =>
          have hcr := hsim.toMemSim.coerceCallArgs hcs
          rw [map_argVals_id, map_val_id] at hcr
          rw [hcr, Option.some.injEq] at hcoerce_r; subst hcoerce_r
          obtain ⟨ms', hps, hsim', hcb', hhid'⟩ :=
            MemHide.pushCallParams_rev 0 (fn.params.zip (coerced_s.take fn.params.length))
              ((prog.fnStatics sym) ++ prog.globalEnv) [] hsim (fun _ hm => by cases hm) hpush_r
          exact ⟨_, Step.call_internal hds hfn hcs hps,
            RunStateHide.running hsim' hcb' ⟨hblks, hk⟩, hInvFrame mr mr' os_r hhid' hInv⟩
      | allocStr _ _ _ _ _ _ _ _ _ | allocLocal _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr
    | @call_internal_ub _ sym fnTy fn argVals_r fs ctx env_r blks_r mr_r os_r' k_r hdr hfn hbad_r =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ | returned _ _ _ => obtain ⟨_, hEq, _⟩ := hsr; cases hEq
        | ub => exact False.elim hsr
      | callFn sym_s fnTy_s argVals_s fs_s ctx_s env_s blks_s ms_s os_s' k_s =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hpost
        cases hsr
        exfalso
        refine absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.call_internal_ub hds hfn ?_)))
        intro coerced_s base0 callEnv callBlks ms' hcs hps
        have hcr := hsim.toMemSim.coerceCallArgs hcs
        rw [map_argVals_id, map_val_id] at hcr
        obtain ⟨mr', hpr, _⟩ :=
          MemHide.pushCallParams_fwd 0 (fn.params.zip (coerced_s.take fn.params.length))
            ((prog.fnStatics sym) ++ prog.globalEnv) [] hsim (fun _ hm => by cases hm) hps
        exact hbad_r coerced_s base0 callEnv callBlks mr' hcr hpr
      | allocStr _ _ _ _ _ _ _ _ _ | allocLocal _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr
    | @call_ext _ sym fnTy retTy paramTys variadic argVals_r coerced_r fs ctx env_r blks_r mr_r os_r' out_r k_r hdr hnfn hsig hcoerce_r hext_r =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ | returned _ _ _ => obtain ⟨_, hEq, _⟩ := hsr; cases hEq
        | ub => exact False.elim hsr
      | callFn sym_s fnTy_s argVals_s fs_s ctx_s env_s blks_s ms_s os_s' k_s =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hpost
        cases hsr
        cases hcs : Sem.coerceCallArgs ms_s paramTys variadic argVals_r with
        | none =>
          exfalso
          refine absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.call_ext_ub hds hnfn ?_)))
          rintro ⟨rt, pts, va, cs, hsig', hcs'⟩
          rw [hsig] at hsig'; cases hsig'; rw [hcs] at hcs'; cases hcs'
        | some coerced_s =>
          have hcr := hsim.toMemSim.coerceCallArgs hcs
          rw [map_argVals_id, map_val_id] at hcr
          rw [hcr, Option.some.injEq] at hcoerce_r; subst hcoerce_r
          have hex := hExt ms_s mr os_s' os_r sym coerced_s out_r hsim hInv hext_r
          cases out_r with
          | ub =>
            exfalso
            exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.call_ext hds hnfn hsig hcs hex)))
          | ok ret mr' os_r'' =>
            rcases hex with hub_s | ⟨ms', os_s'', hext_s, hsim', hInv'⟩
            · exfalso
              exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.call_ext hds hnfn hsig hcs hub_s)))
            · exact ⟨_, Step.call_ext hds hnfn hsig hcs hext_s,
                RunStateHide.running hsim' hblks hk, hInv'⟩
      | allocStr _ _ _ _ _ _ _ _ _ | allocLocal _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr
    | @call_ext_ub _ sym fnTy argVals_r fs ctx env_r blks_r mr_r os_r' k_r hdr hnfn hbad_r =>
      have hsr := hsim_step_r _ hdr
      cases ds with
      | next ss' =>
        cases ss' with
        | running _ _ _ _ _ _ | returned _ _ _ => obtain ⟨_, hEq, _⟩ := hsr; cases hEq
        | ub => exact False.elim hsr
      | callFn sym_s fnTy_s argVals_s fs_s ctx_s env_s blks_s ms_s os_s' k_s =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hpost
        cases hsr
        exfalso
        refine absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.call_ext_ub hds hnfn ?_)))
        rintro ⟨rt, pts, va, cs, hsig', hcs'⟩
        have hcr := hsim.toMemSim.coerceCallArgs hcs'
        rw [map_argVals_id, map_val_id] at hcr
        exact hbad_r ⟨rt, pts, va, cs, hsig', hcr⟩
      | allocStr _ _ _ _ _ _ _ _ _ | allocLocal _ _ _ _ _ _ _ _ => cases hsr
      | readUndefInt _ _ _ _ _ _ _ _ _ _ => exact False.elim hsr

/-- Multi-step backward simulation under identity-permutation hidden-block masking. -/
theorem star_sim_id {prog : Prog} {cfg : PointerConfig}
    (hnoZero : cfg.allowAddZeroAny = false) (hnoUndef : cfg.allowUndefUIntRead = false)
    {ext_s ext_r : ExtHandler} {hidden : BlockId → Prop}
    {Inv : Mem → OSState → Prop}
    (hInvFrame : ∀ m m' os, (∀ r, hidden r → m'.blocks r = m.blocks r) → Inv m os → Inv m' os)
    (hExt : ∀ ms mr os_s os_r sym coerced out_r,
      MemHide hidden ms mr → Inv mr os_r →
      ext_r sym coerced mr os_r out_r →
      match out_r with
      | .ub => ext_s sym coerced ms os_s .ub
      | .ok ret mr' os_r' =>
          ext_s sym coerced ms os_s .ub ∨
          ∃ ms' os_s',
            ext_s sym coerced ms os_s (.ok ret ms' os_s') ∧
            MemHide hidden ms' mr' ∧ Inv mr' os_r')
    {ss0 sr0 sr' : RunState}
    (hsafe0 : Safe prog cfg ext_s ss0)
    (hrel0 : RunStateHide hidden ss0 sr0)
    (hInv0 : RunStateInv Inv sr0)
    (hstar : Star (Step prog cfg ext_r) sr0 sr') :
    ∃ ss', Star (Step prog cfg ext_s) ss0 ss' ∧ RunStateHide hidden ss' sr' ∧
      RunStateInv Inv sr' := by
  induction hstar with
  | refl => exact ⟨ss0, Star.refl ss0, hrel0, hInv0⟩
  | tail _ hstep ih =>
    obtain ⟨ssMid, hstarMid, hrelMid, hInvMid⟩ := ih
    have hsafeMid : Safe prog cfg ext_s ssMid :=
      fun s' hst => hsafe0 s' (C99.Proof.star_trans hstarMid hst)
    obtain ⟨ssEnd, hstepS, hrelEnd, hInvEnd⟩ :=
      step_sim_id hnoZero hnoUndef hInvFrame hExt hsafeMid hrelMid hInvMid hstep
    exact ⟨ssEnd, Star.tail hstarMid hstepS, hrelEnd, hInvEnd⟩

end Libpsl.Proof.Psl
