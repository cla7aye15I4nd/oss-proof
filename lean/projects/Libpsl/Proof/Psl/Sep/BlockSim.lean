import C99.Proof.WP

/-!
# Block-Renaming & Masked-Memory Simulation (`Libpsl.Proof.Psl.Sep.BlockSim`)

Generic simulation machinery for `C99.Sem.Step` under a total block bijection
`π : BlockPerm` and a set `hidden : BlockId → Prop` of real-memory blocks that
are absent from the shadow memory `ms` (`ms.blocks b = none` when `hidden (π b)`):
- Every `stepDet` / `Step` (under `cfg.allowUndefUIntRead = false`, `cfg.allowAddZeroAny = false`)
  on a `Safe` shadow state `ss` simulates the corresponding real step on `sr = mapRunState π ss`
  while leaving all `hidden` blocks untouched.
- Instantiated with `π = id` and `hidden := (· = eBlk)` in `LoaderErrno.lean` to lift
  `psl_load_fp` to `ErrnoSlot` preservation with zero duplication of `LoaderFp.lean`.
- Instantiated with per-thread bijections `π_i` and `hidden_i` in `PoolSim.lean` to prove
  `Goal.concurrent_read_safety` via `ThreadPool.prefix_invariant`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Proof

/-! ## 1. Total Block Bijections & Structural Renaming -/

structure BlockPerm where
  toFun : BlockId → BlockId
  invFun : BlockId → BlockId
  left_inv : ∀ b, invFun (toFun b) = b
  right_inv : ∀ b, toFun (invFun b) = b

namespace BlockPerm

instance : CoeFun BlockPerm (fun _ => BlockId → BlockId) := ⟨BlockPerm.toFun⟩

def id : BlockPerm := ⟨_root_.id, _root_.id, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem id_apply (b : BlockId) : BlockPerm.id b = b := rfl
@[simp] theorem id_inv (b : BlockId) : BlockPerm.id.invFun b = b := rfl

theorem inj (π : BlockPerm) {a b : BlockId} (h : π a = π b) : a = b := by
  have := congrArg π.invFun h
  rwa [π.left_inv, π.left_inv] at this

theorem eq_iff (π : BlockPerm) (a b : BlockId) : π a = π b ↔ a = b :=
  ⟨π.inj, fun h => h ▸ rfl⟩

theorem beq_eq (π : BlockPerm) (a b : BlockId) : (π a == π b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : π a ≠ π b := fun heq => h (π.inj heq)
    rw [beq_false_of_ne h, beq_false_of_ne hne]

/-- Transposition swapping `u` and `v`. -/
def swapFun (u v x : BlockId) : BlockId :=
  if x = u then v else if x = v then u else x

theorem swapFun_invol (u v x : BlockId) : swapFun u v (swapFun u v x) = x := by
  unfold swapFun
  by_cases h1 : x = u
  · subst x; by_cases h2 : v = u <;> simp [h2]
  · by_cases h2 : x = v
    · subst x; simp [h1]
    · simp [h1, h2]

def swap (u v : BlockId) : BlockPerm :=
  ⟨swapFun u v, swapFun u v, swapFun_invol u v, swapFun_invol u v⟩

def comp (π2 π1 : BlockPerm) : BlockPerm :=
  ⟨fun b => π2 (π1 b), fun b => π1.invFun (π2.invFun b),
   fun b => by simp [π2.left_inv, π1.left_inv],
   fun b => by simp [π1.right_inv, π2.right_inv]⟩

/-- Update `π` so that `bs` maps to `br` by post-composing with `swap br (π bs)`. -/
def redirect (π : BlockPerm) (bs br : BlockId) : BlockPerm :=
  comp (swap br (π bs)) π

theorem redirect_at (π : BlockPerm) (bs br : BlockId) :
    π.redirect bs br bs = br := by
  simp only [redirect, comp, swap, swapFun]
  by_cases h : π bs = br
  · simp [h]
  · simp [h]

theorem redirect_ne (π : BlockPerm) {bs br x : BlockId}
    (hx : x ≠ bs) (hbr : π x ≠ br) :
    π.redirect bs br x = π x := by
  have hne : π x ≠ π bs := fun heq => hx (π.inj heq)
  simp [redirect, comp, swap, swapFun, hbr, hne]

theorem redirect_inv_at (π : BlockPerm) (bs br : BlockId) :
    (π.redirect bs br).invFun br = bs := by
  simp only [redirect, comp, swap, swapFun, ↓reduceIte, π.left_inv]

theorem redirect_inv_ne (π : BlockPerm) {bs br r : BlockId}
    (hr1 : r ≠ br) (hr2 : r ≠ π bs) :
    (π.redirect bs br).invFun r = π.invFun r := by
  simp [redirect, comp, swap, swapFun, hr1, hr2]

end BlockPerm

def mapVal (π : BlockPerm) : Val → Val
  | .ptr b o origin => .ptr (π b) o origin
  | v => v

@[simp] theorem mapVal_id (v : Val) : mapVal .id v = v := by cases v <;> rfl

def mapByte (π : BlockPerm) : MemByte → MemByte
  | .ptrFrag b o i origin => .ptrFrag (π b) o i origin
  | mb => mb

@[simp] theorem mapByte_id (mb : MemByte) : mapByte .id mb = mb := by cases mb <;> rfl

@[simp] theorem mapByte_id_list (bs : List MemByte) : bs.map (mapByte .id) = bs := by
  induction bs <;> simp [*]

def mapBlock (π : BlockPerm) (blk : Block) : Block :=
  { blk with bytes := fun i => mapByte π (blk.bytes i) }

@[simp] theorem mapBlock_id (blk : Block) : mapBlock .id blk = blk := by
  cases blk; simp [mapBlock]

def mapEnv (π : BlockPerm) (env : Env) : Env :=
  env.map fun (x, b, ty) => (x, π b, ty)

@[simp] theorem mapEnv_id (env : Env) : mapEnv .id env = env := by
  induction env with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨x, b, ty⟩; simp [mapEnv]

def mapModEntry (π : BlockPerm) (e : ModEntry) : ModEntry :=
  { e with bid := π e.bid }

def mapModSet (π : BlockPerm) (ms : ModSet) : ModSet :=
  ms.map (mapModEntry π)

@[simp] theorem mapModSet_id (ms : ModSet) : mapModSet .id ms = ms := by
  induction ms with
  | nil => rfl
  | cons hd tl ih => cases hd; simpa [mapModSet, mapModEntry] using ih

def mapExprRes (π : BlockPerm) : ExprRes → ExprRes
  | .rval v ty => .rval (mapVal π v) ty
  | .lval b o ty origin => .lval (π b) o ty origin
  | .structVal bs ty => .structVal (bs.map (mapByte π)) ty

@[simp] theorem mapExprRes_id (rv : ExprRes) : mapExprRes .id rv = rv := by
  cases rv <;> simp [mapExprRes]

def mapExprFrame (π : BlockPerm) : ExprFrame → ExprFrame
  | .binRhsF op v1 t1 => .binRhsF op (mapVal π v1) t1
  | .indexIdxF w p pty bound => .indexIdxF w (mapVal π p) pty bound
  | .assignRhsF op b o lty => .assignRhsF op (π b) o lty
  | .callArgF sym fnTy done todo =>
      .callArgF sym fnTy (done.map fun (v, ty) => (mapVal π v, ty)) todo
  | .compInitF ty buf off fty todo =>
      .compInitF ty (buf.map (mapByte π)) off fty todo
  | f => f

theorem subscriptAddress_map (π : BlockPerm) (w : Want) (fs : List ExprFrame) :
    subscriptAddress w (fs.map (mapExprFrame π)) = subscriptAddress w fs := by
  cases w <;> cases fs with
  | nil => rfl
  | cons f _ => cases f <;> rfl

@[simp] theorem mapExprFrame_id (f : ExprFrame) : mapExprFrame .id f = f := by
  cases f <;> simp [mapExprFrame]

@[simp] theorem mapExprFrame_id_list (fs : List ExprFrame) : fs.map (mapExprFrame .id) = fs := by
  induction fs <;> simp [*]

def mapExprState (π : BlockPerm) : ExprState → ExprState
  | .eval w e fs => .eval w e (fs.map (mapExprFrame π))
  | .ret rv fs => .ret (mapExprRes π rv) (fs.map (mapExprFrame π))

@[simp] theorem mapExprState_id (es : ExprState) : mapExprState .id es = es := by
  cases es <;> simp [mapExprState]

def mapControl (π : BlockPerm) : Control → Control
  | .stmt s => .stmt s
  | .expr es ctx mods => .expr (mapExprState π es) ctx (mapModSet π mods)

@[simp] theorem mapControl_id (ctrl : Control) : mapControl .id ctrl = ctrl := by
  cases ctrl <;> simp [mapControl]

def mapCont (π : BlockPerm) : Cont → Cont
  | .stop rt => .stop rt
  | .stmts ss k => .stmts ss (mapCont π k)
  | .blockEnd env blks k => .blockEnd (mapEnv π env) (blks.map π) (mapCont π k)
  | .loop c? stp? body isDo k => .loop c? stp? body isDo (mapCont π k)
  | .switchCont k => .switchCont (mapCont π k)
  | .callFrame re rb rt body fs ctx k =>
      .callFrame (mapEnv π re) (rb.map π) rt body (fs.map (mapExprFrame π)) ctx (mapCont π k)

@[simp] theorem mapBlockId_id_list (bs : List BlockId) : bs.map BlockPerm.id = bs := by
  induction bs <;> simp [*]

@[simp] theorem mapCont_id (k : Cont) : mapCont .id k = k := by
  induction k <;> simp [mapCont, *]

/-! ## 2. Block-Set Visibility Predicates (for Agreement Under `redirect`) -/

def ValIn (P : BlockId → Prop) : Val → Prop
  | .ptr b _ _ => P b
  | _ => True

def ByteIn (P : BlockId → Prop) : MemByte → Prop
  | .ptrFrag b _ _ _ => P b
  | _ => True

def BlockIn (P : BlockId → Prop) (blk : Block) : Prop :=
  ∀ i, ByteIn P (blk.bytes i)

def EnvIn (P : BlockId → Prop) (env : Env) : Prop :=
  ∀ x b ty, (x, b, ty) ∈ env → P b

def ModSetIn (P : BlockId → Prop) (ms : ModSet) : Prop :=
  ∀ e ∈ ms, P e.bid

def ExprResIn (P : BlockId → Prop) : ExprRes → Prop
  | .rval v _ => ValIn P v
  | .lval b _ _ _ => P b
  | .structVal bs _ => ∀ mb ∈ bs, ByteIn P mb

def ExprFrameIn (P : BlockId → Prop) : ExprFrame → Prop
  | .binRhsF _ v _ => ValIn P v
  | .indexIdxF _ p _ _ => ValIn P p
  | .assignRhsF _ b _ _ => P b
  | .callArgF _ _ done _ => ∀ v ty, (v, ty) ∈ done → ValIn P v
  | .compInitF _ buf _ _ _ => ∀ mb ∈ buf, ByteIn P mb
  | _ => True

def ExprStateIn (P : BlockId → Prop) : ExprState → Prop
  | .eval _ _ fs => ∀ f ∈ fs, ExprFrameIn P f
  | .ret rv fs => ExprResIn P rv ∧ ∀ f ∈ fs, ExprFrameIn P f

def ControlIn (P : BlockId → Prop) : Control → Prop
  | .stmt _ => True
  | .expr es _ mods => ExprStateIn P es ∧ ModSetIn P mods

def ContIn (P : BlockId → Prop) : Cont → Prop
  | .stop _ => True
  | .stmts _ k | .loop _ _ _ _ k | .switchCont k => ContIn P k
  | .blockEnd env blks k => EnvIn P env ∧ (∀ b ∈ blks, P b) ∧ ContIn P k
  | .callFrame re rb _ _ fs _ k =>
      EnvIn P re ∧ (∀ b ∈ rb, P b) ∧ (∀ f ∈ fs, ExprFrameIn P f) ∧ ContIn P k

theorem mapVal_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {v : Val} (hv : ValIn P v) :
    mapVal π1 v = mapVal π2 v := by
  cases v with
  | ptr b o => simp [mapVal, h b hv]
  | _ => rfl

theorem mapByte_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {mb : MemByte} (hmb : ByteIn P mb) :
    mapByte π1 mb = mapByte π2 mb := by
  cases mb with
  | ptrFrag b o i => simp [mapByte, h b hmb]
  | _ => rfl

theorem mapBlock_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {blk : Block} (hblk : BlockIn P blk) :
    mapBlock π1 blk = mapBlock π2 blk := by
  cases blk; simp only [mapBlock, Block.mk.injEq, true_and]
  funext i; exact mapByte_agree h (hblk i)

theorem mapEnv_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {env : Env} (henv : EnvIn P env) :
    mapEnv π1 env = mapEnv π2 env := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, b, ty⟩
    simp only [mapEnv, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact ⟨h b (henv x b ty (by simp)),
      ih (fun x' b' ty' hm => henv x' b' ty' (by simp [hm]))⟩

theorem mapModSet_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {ms : ModSet} (hms : ModSetIn P ms) :
    mapModSet π1 ms = mapModSet π2 ms := by
  induction ms with
  | nil => rfl
  | cons hd tl ih =>
    simp only [mapModSet, mapModEntry, List.map_cons, List.cons.injEq]
    exact ⟨by rw [h hd.bid (hms hd (by simp))],
      ih (fun e hm => hms e (by simp [hm]))⟩

theorem mapExprRes_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {rv : ExprRes} (hrv : ExprResIn P rv) :
    mapExprRes π1 rv = mapExprRes π2 rv := by
  cases rv with
  | rval v ty => simp [mapExprRes, mapVal_agree h hrv]
  | lval b o ty => simp [mapExprRes, h b hrv]
  | structVal bs ty =>
    simp only [mapExprRes, ExprRes.structVal.injEq, and_true]
    exact List.map_congr_left (fun mb hm => mapByte_agree h (hrv mb hm))

theorem mapExprFrame_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {f : ExprFrame} (hf : ExprFrameIn P f) :
    mapExprFrame π1 f = mapExprFrame π2 f := by
  cases f with
  | binRhsF op v t => simp [mapExprFrame, mapVal_agree h hf]
  | indexIdxF w p pt bound => simp [mapExprFrame, mapVal_agree h hf]
  | assignRhsF op b o lt => simp [mapExprFrame, h b hf]
  | callArgF sym ft done todo =>
    simp only [mapExprFrame, ExprFrame.callArgF.injEq, true_and, and_true]
    refine List.map_congr_left (fun p hm => ?_)
    rcases p with ⟨v, ty⟩
    simp [mapVal_agree h (hf v ty hm)]
  | compInitF ty buf off fty todo =>
    simp only [mapExprFrame, ExprFrame.compInitF.injEq, true_and, and_true]
    exact List.map_congr_left (fun mb hm => mapByte_agree h (hf mb hm))
  | _ => rfl

theorem mapExprState_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {es : ExprState} (hes : ExprStateIn P es) :
    mapExprState π1 es = mapExprState π2 es := by
  cases es with
  | eval w e fs =>
    simp only [mapExprState, ExprState.eval.injEq, true_and]
    exact List.map_congr_left (fun f hm => mapExprFrame_agree h (hes f hm))
  | ret rv fs =>
    simp only [mapExprState, ExprState.ret.injEq]
    exact ⟨mapExprRes_agree h hes.1, List.map_congr_left (fun f hm => mapExprFrame_agree h (hes.2 f hm))⟩

theorem mapControl_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {ctrl : Control} (hc : ControlIn P ctrl) :
    mapControl π1 ctrl = mapControl π2 ctrl := by
  cases ctrl with
  | stmt s => rfl
  | expr es ctx mods =>
    simp [mapControl, mapExprState_agree h hc.1, mapModSet_agree h hc.2]

theorem mapCont_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {k : Cont} (hk : ContIn P k) :
    mapCont π1 k = mapCont π2 k := by
  induction k with
  | stop _ => rfl
  | stmts _ rest ih => simp [mapCont, ih hk]
  | loop _ _ _ _ rest ih => simp [mapCont, ih hk]
  | switchCont rest ih => simp [mapCont, ih hk]
  | blockEnd env blks rest ih =>
    simp only [mapCont, Cont.blockEnd.injEq]
    exact ⟨mapEnv_agree h hk.1, List.map_congr_left (fun b hm => h b (hk.2.1 b hm)), ih hk.2.2⟩
  | callFrame re rb rt body fs ctx rest ih =>
    simp only [mapCont, Cont.callFrame.injEq, true_and]
    exact ⟨mapEnv_agree h hk.1, List.map_congr_left (fun b hm => h b (hk.2.1 b hm)),
      List.map_congr_left (fun f hm => mapExprFrame_agree h (hk.2.2.1 f hm)), ih hk.2.2.2⟩

theorem mapList_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {bs : List BlockId} (hbs : ∀ b ∈ bs, P b) :
    bs.map π1 = bs.map π2 :=
  List.map_congr_left (fun b hm => h b (hbs b hm))

/-! ## 3. Masked-Memory Relation & Core Semantics Equivariance -/

/-- Shadow memory `ms` embeds into real memory `mr` via `π`, hiding blocks satisfying `hidden`:
- Every non-hidden real slot `π b` agrees exactly with `ms.blocks b` (renamed via `π`).
- Every hidden real slot `π b` is absent in `ms` (`ms.blocks b = none`), so shadow execution
  never accesses hidden blocks.
- Every block allocated by `ms` (`b < ms.nextBlock`) maps below `mr.nextBlock`, so any fresh
  allocation at `mr.nextBlock` is disjoint from `π(0 .. ms.nextBlock - 1)`. -/
structure MemSim (π : BlockPerm) (hidden : BlockId → Prop) (ms mr : Mem) : Prop where
  nonhidden : ∀ b, ¬ hidden (π b) → mr.blocks (π b) = (ms.blocks b).map (mapBlock π)
  hidden_none : ∀ b, hidden (π b) → ms.blocks b = none
  lt_next : ∀ b, b < ms.nextBlock → π b < mr.nextBlock
  hidden_lt : ∀ r, hidden r → r < mr.nextBlock

theorem MemSim.blocks_some {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {b : BlockId} {blk : Block}
    (hb : ms.blocks b = some blk) :
    ¬ hidden (π b) ∧ mr.blocks (π b) = some (mapBlock π blk) := by
  have hnh : ¬ hidden (π b) := fun hh => by rw [hsim.hidden_none b hh] at hb; cases hb
  exact ⟨hnh, by rw [hsim.nonhidden b hnh, hb]; rfl⟩

@[simp] private theorem guard_opt_true : (guard True : Option Unit) = some () := rfl
@[simp] private theorem guard_opt_false : (guard False : Option Unit) = none := rfl
@[simp] private theorem opt_bind_some {α β} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl
@[simp] private theorem opt_bind_none {α β} (f : α → Option β) : (none >>= f) = none := rfl
private theorem opt_guard_true {p : Prop} [Decidable p] (hp : p) :
    (guard p : Option Unit) = some () := by simp [guard, hp]
private theorem opt_guard_false {p : Prop} [Decidable p] (hp : ¬ p) :
    (guard p : Option Unit) = none := by simp [guard, hp, failure]
private theorem opt_bind_eq_some {α β} {o : Option α} {f : α → Option β} {y : β} :
    (o >>= f) = some y ↔ ∃ x, o = some x ∧ f x = some y := by cases o <;> simp
private theorem opt_guard_bind_eq_some {β} {p : Prop} [Decidable p] {f : Unit → Option β} {y : β} :
    ((guard p : Option Unit) >>= f) = some y ↔ p ∧ f () = some y := by
  by_cases h : p <;> simp [guard, h, failure]

theorem MemSim.readBytes {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {b : BlockId} {off : Int64} {n : Nat} {bs : List MemByte}
    (hr : ms.readBytes b off n = some bs) :
    mr.readBytes (π b) off n = some (bs.map (mapByte π)) := by
  unfold Mem.readBytes at hr ⊢
  cases hb : ms.blocks b with
  | none => simp [hb] at hr
  | some blk =>
    rw [hb] at hr
    obtain ⟨_, hrb⟩ := hsim.blocks_some hb
    rw [hrb]
    simp only [bind, Option.bind, pure, Pure.pure] at hr ⊢
    by_cases hin : Mem.inBounds blk off n = true
    · have hin' : Mem.inBounds (mapBlock π blk) off n = true := hin
      simp only [hin, hin', guard_opt_true, Option.some.injEq] at hr ⊢
      subst hr
      simp [mapBlock, List.map_map, Function.comp_def]
    · simp [hin] at hr

theorem MemSim.writeBytes {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    (hsim : MemSim π hidden ms mr) {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : ms.writeBytes b off bs = some ms') :
    ∃ mr', mr.writeBytes (π b) off (bs.map (mapByte π)) = some mr' ∧
      MemSim π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  have ⟨blk, hb, hperm, hin⟩ : ∃ blk, ms.blocks b = some blk ∧ blk.perm = .rw ∧
      Mem.inBounds blk off bs.length = true := by
    unfold Mem.writeBytes at hw
    split at hw
    · cases hw
    · next blk hblk =>
      split at hw
      · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨blk, hblk, hc.1, hc.2⟩
      · cases hw
  obtain ⟨hnh, hrb⟩ := hsim.blocks_some hb
  have hmr_ex : ∃ mr', mr.writeBytes (π b) off (bs.map (mapByte π)) = some mr' := by
    unfold Mem.writeBytes
    split
    · next hnone => rw [hrb] at hnone; cases hnone
    · next blk' hblk' =>
      rw [hrb] at hblk'; cases hblk'
      have hin' : Mem.inBounds (mapBlock π blk) off (bs.map (mapByte π)).length = true := by
        rw [List.length_map]; exact hin
      have hcond : ((mapBlock π blk).perm == .rw &&
          Mem.inBounds (mapBlock π blk) off (bs.map (mapByte π)).length) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hperm, hin'⟩
      split
      · exact ⟨_, rfl⟩
      · contradiction
  obtain ⟨mr', hwr'⟩ := hmr_ex
  have hms_eq := writeBytes_blocks_eq hb hw
  have hmr_eq := writeBytes_blocks_eq hrb hwr'
  have hms_nxt : ms'.nextBlock = ms.nextBlock := by
    unfold Mem.writeBytes at hw; split at hw
    · cases hw
    · split at hw
      · cases hw; rfl
      · cases hw
  have hmr_nxt : mr'.nextBlock = mr.nextBlock := by
    unfold Mem.writeBytes at hwr'; split at hwr'
    · cases hwr'
    · split at hwr'
      · cases hwr'; rfl
      · cases hwr'
  refine ⟨mr', hwr', ⟨?_, ?_, fun x hx => hmr_nxt ▸ hsim.lt_next x (hms_nxt ▸ hx),
      fun r hr => hmr_nxt ▸ hsim.hidden_lt r hr⟩,
    fun r hr => writeBytes_blocks_ne hwr' hr,
    fun r hr => writeBytes_blocks_ne hwr' (fun heq => hnh (heq ▸ hr)), hmr_nxt⟩
  · intro x hx
    by_cases hxb : x = b
    · subst hxb
      rw [hms_eq, hmr_eq]
      simp only [Option.map_some, Option.some.injEq, mapBlock, Block.mk.injEq, true_and]
      funext i
      simp only [List.length_map]
      split
      · rename_i hrange
        have hi : i - off.toInt.toNat < bs.length := by omega
        rw [List.getElem?_eq_getElem (by simp; exact hi), List.getElem?_eq_getElem hi]
        simp
      · rfl
    · have hne : π x ≠ π b := fun heq => hxb (π.inj heq)
      rw [writeBytes_blocks_ne hwr' hne, writeBytes_blocks_ne hw hxb]
      exact hsim.nonhidden x hx
  · intro x hx
    have hxb : x ≠ b := fun heq => hnh (heq ▸ hx)
    rw [writeBytes_blocks_ne hw hxb]
    exact hsim.hidden_none x hx

theorem MemSim.addrOf {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {b : BlockId} {off : Int64} {a : UInt64}
    (ha : ms.addrOf b off = some a) :
    mr.addrOf (π b) off = some a := by
  unfold Mem.addrOf at ha ⊢
  cases hb : ms.blocks b with
  | none => simp [hb] at ha
  | some blk =>
    rw [hb] at ha
    obtain ⟨_, hrb⟩ := hsim.blocks_some hb
    rw [hrb]; exact ha

theorem MemSim.freeStack {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {blks : List BlockId}
    (hvis : ∀ b ∈ blks, ¬ hidden (π b)) :
    MemSim π hidden (ms.freeStack blks) (mr.freeStack (blks.map π)) ∧
    (∀ r, hidden r → (mr.freeStack (blks.map π)).blocks r = mr.blocks r) := by
  have hmem_iff : ∀ x, π x ∈ blks.map π ↔ x ∈ blks := by
    intro x; simp only [List.mem_map]
    exact ⟨fun ⟨y, hy, heq⟩ => π.inj heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  refine ⟨⟨?_, ?_, hsim.lt_next, hsim.hidden_lt⟩, ?_⟩
  · intro b hb
    unfold Mem.freeStack
    dsimp only
    rw [hsim.nonhidden b hb]
    cases hs : ms.blocks b with
    | none => simp
    | some blk =>
      simp only [Option.map_some]
      have hkEq : (mapBlock π blk).kind = blk.kind := rfl
      by_cases hbm : b ∈ blks
      · have hbm' : π b ∈ blks.map π := (hmem_iff b).mpr hbm
        by_cases hk : blk.kind = .stack <;> simp [hbm, hbm', hkEq, hk]
      · have hbm' : π b ∉ blks.map π := fun h => hbm ((hmem_iff b).mp h)
        simp [hbm, hbm']
  · intro b hb
    unfold Mem.freeStack; dsimp only
    simp [hsim.hidden_none b hb]
  · intro r hr
    have hnot : r ∉ blks.map π := by
      intro hm; simp only [List.mem_map] at hm
      obtain ⟨b, hb, rfl⟩ := hm; exact hvis b hb hr
    unfold Mem.freeStack; dsimp only
    cases mr.blocks r <;> simp [hnot]

/-- Fresh allocation in `ms` and `mr` redirects `π` at `ms.nextBlock ↦ mr.nextBlock`,
preserving `π` on every `b < ms.nextBlock`, preserving `MemSim`, and leaving all existing
real blocks `< mr.nextBlock` (including all `hidden` blocks) unchanged. -/
theorem MemSim.alloc {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr)
    {sz al : Nat} {perm : Perm} {kind : AllocKind} {base : UInt64}
    {init : Nat → MemByte} (hinit : ∀ i, ByteIn (· < ms.nextBlock) (init i))
    (hs : sz < ptrDiffLimit) (ha : 0 < al) (hb : base.toNat % al = 0)
    (hBlocksIn : ∀ b blk, ms.blocks b = some blk → BlockIn (· < ms.nextBlock) blk)
    {bs br : BlockId} {ms' mr' : Mem}
    (hsAlloc : ms.alloc sz al perm kind base init hs ha hb = (bs, ms'))
    (hrAlloc : mr.alloc sz al perm kind base (fun i => mapByte π (init i)) hs ha hb = (br, mr')) :
    let π' := π.redirect ms.nextBlock mr.nextBlock
    bs = ms.nextBlock ∧ br = mr.nextBlock ∧
    π' bs = br ∧
    (∀ b, b < ms.nextBlock → π' b = π b) ∧
    MemSim π' hidden ms' mr' ∧
    (∀ r, r ≠ mr.nextBlock → mr'.blocks r = mr.blocks r) ∧
    (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
    (∀ b blk, ms'.blocks b = some blk → BlockIn (· < ms'.nextBlock) blk) := by
  have hbs : bs = ms.nextBlock := (congrArg Prod.fst hsAlloc).symm
  have hms' : ms' = (ms.alloc sz al perm kind base init hs ha hb).2 := (congrArg Prod.snd hsAlloc).symm
  have hbr : br = mr.nextBlock := (congrArg Prod.fst hrAlloc).symm
  have hmr' : mr' = (mr.alloc sz al perm kind base (fun i => mapByte π (init i)) hs ha hb).2 :=
    (congrArg Prod.snd hrAlloc).symm
  subst hbs hms' hbr hmr'
  dsimp only
  let π' := π.redirect ms.nextBlock mr.nextBlock
  have hagree : ∀ b, b < ms.nextBlock → π' b = π b := fun b hlt =>
    π.redirect_ne (Nat.ne_of_lt hlt) (Nat.ne_of_lt (hsim.lt_next b hlt))
  have hbr_nh : ¬ hidden mr.nextBlock := fun hh => Nat.lt_irrefl _ (hsim.hidden_lt _ hh)
  refine ⟨rfl, rfl, π.redirect_at ms.nextBlock mr.nextBlock, hagree, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b hb
    by_cases hEq : b = ms.nextBlock
    · subst hEq
      have hπb : π' ms.nextBlock = mr.nextBlock := π.redirect_at ms.nextBlock mr.nextBlock
      rw [hπb, alloc_blocks_eq, alloc_blocks_eq]
      simp only [Option.map_some, Option.some.injEq, mapBlock, Block.mk.injEq, true_and]
      funext i
      exact (mapByte_agree hagree (hinit i)).symm
    · have hne : π' b ≠ mr.nextBlock := fun heq => hEq (π'.inj (heq.trans (π.redirect_at _ _).symm))
      rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hEq]
      by_cases hlt : b < ms.nextBlock
      · rw [hagree b hlt] at hb ⊢
        rw [hsim.nonhidden b hb]
        cases hmb : ms.blocks b with
        | none => rfl
        | some blk =>
          simp only [Option.map_some, Option.some.injEq]
          exact (mapBlock_agree hagree (hBlocksIn b blk hmb)).symm
      · have hmsN : ms.blocks b = none := ms.fresh b (Nat.le_of_not_lt hlt)
        rw [hmsN, Option.map_none]
        by_cases hlt' : π' b < mr.nextBlock
        · -- `π' b = π ms.nextBlock` when `π b = mr.nextBlock`, else `π' b = π b`
          have hb_inv : π.invFun (π' b) ≥ ms.nextBlock :=
            Classical.byContradiction fun hlt_inv => by
              have hlt_inv' : π.invFun (π' b) < ms.nextBlock := Nat.lt_of_not_le hlt_inv
              have h1 := hagree (π.invFun (π' b)) hlt_inv'
              rw [π.right_inv] at h1
              have h2 := π'.inj h1
              exact hlt (h2 ▸ hlt_inv')
          have hnh0 : ¬ hidden (π (π.invFun (π' b))) := by rwa [π.right_inv]
          have h3 := hsim.nonhidden (π.invFun (π' b)) hnh0
          rw [π.right_inv, ms.fresh _ hb_inv] at h3
          exact h3
        · exact mr.fresh _ (Nat.le_of_not_lt hlt')
  · intro b hb
    have hne : b ≠ ms.nextBlock := fun hEq => by
      subst hEq; rw [π.redirect_at] at hb; exact hbr_nh hb
    rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne]
    by_cases hlt : b < ms.nextBlock
    · rw [hagree b hlt] at hb
      exact hsim.hidden_none b hb
    · exact ms.fresh b (Nat.le_of_not_lt hlt)
  · intro b hlt
    change b < ms.nextBlock + 1 at hlt
    change π' b < mr.nextBlock + 1
    by_cases hEq : b = ms.nextBlock
    · subst hEq; rw [π.redirect_at]; exact Nat.lt_succ_self _
    · have hlt' : b < ms.nextBlock := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hEq
      rw [hagree b hlt']; exact Nat.lt_succ_of_lt (hsim.lt_next b hlt')
  · intro r hr
    change r < mr.nextBlock + 1
    exact Nat.lt_succ_of_lt (hsim.hidden_lt r hr)
  · intro r hr; exact alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hr
  · intro r hr
    exact alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (hsim.hidden_lt r hr))
  · intro b blk hmb
    change BlockIn (· < ms.nextBlock + 1) blk
    by_cases hEq : b = ms.nextBlock
    · subst hEq
      rw [alloc_blocks_eq] at hmb; cases hmb
      intro i; dsimp only; cases hbi : init i with
      | ptrFrag bp _ _ =>
        have := hinit i; rw [hbi] at this; exact Nat.lt_succ_of_lt this
      | _ => trivial
    · rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hEq] at hmb
      intro i; have := hBlocksIn b blk hmb i
      cases hbi : blk.bytes i with
      | ptrFrag bp _ _ => rw [hbi] at this; exact Nat.lt_succ_of_lt this
      | _ => trivial

/-! ## 4. Equivariance of Pure & Memory Helpers -/

@[simp] theorem isTruthy_mapVal (π : BlockPerm) (v : Val) :
    isTruthy (mapVal π v) = isTruthy v := by cases v <;> rfl

@[simp] theorem valAsInt?_mapVal (π : BlockPerm) (v : Val) :
    valAsInt? (mapVal π v) = valAsInt? v := by cases v <;> rfl

@[simp] theorem promoteVariadicArg_mapVal (π : BlockPerm) (v : Val) :
    promoteVariadicArg (mapVal π v) = mapVal π (promoteVariadicArg v) := by
  cases v <;> simp [promoteVariadicArg, mapVal]
  split <;> rfl

theorem evalUnary_mapVal (π : BlockPerm) (op : UnOp) (v : Val) :
    evalUnary op (mapVal π v) = (evalUnary op v).map (fun (rv, rt) => (mapVal π rv, rt)) := by
  have heq : evalUnary op (mapVal π v) = evalUnary op v := by
    cases op with
    | plus | neg => simp [evalUnary, valAsInt?_mapVal]
    | logNot => simp [evalUnary, isTruthy_mapVal]
    | bitNot => cases v <;> rfl
  rw [heq]
  have hof : ∀ k z x, ofIntExact k z = some x → mapVal π x = x := by
    intro k z x hx
    unfold ofIntExact at hx
    split at hx
    · split at hx
      · cases hx; rfl
      · cases hx
    · cases hx; rfl
  have hisInt : ∀ p, evalUnary op v = some p → mapVal π p.1 = p.1 := by
    intro p hp
    cases op with
    | plus =>
      unfold evalUnary at hp; simp only [bind, Option.bind, pure, Pure.pure] at hp
      cases h1 : valAsInt? v with
      | none => rw [h1] at hp; cases hp
      | some pr =>
        rw [h1] at hp; dsimp only at hp
        cases hx : ofIntExact pr.1.promote pr.2 with
        | none => rw [hx] at hp; cases hp
        | some xv => rw [hx] at hp; dsimp only at hp; cases hp; exact hof _ _ _ hx
    | neg =>
      unfold evalUnary at hp; simp only [bind, Option.bind, pure, Pure.pure] at hp
      cases h1 : valAsInt? v with
      | none => rw [h1] at hp; cases hp
      | some pr =>
        rw [h1] at hp; dsimp only at hp
        cases hx : ofIntExact pr.1.promote (-pr.2) with
        | none => rw [hx] at hp; cases hp
        | some xv => rw [hx] at hp; dsimp only at hp; cases hp; exact hof _ _ _ hx
    | bitNot => cases v <;> simp [evalUnary] at hp; subst hp; rfl
    | logNot =>
      unfold evalUnary at hp; simp only [bind, Option.bind, pure, Pure.pure] at hp
      cases h1 : isTruthy v with
      | none => rw [h1] at hp; cases hp
      | some b => rw [h1] at hp; cases hp; rfl
  cases h : evalUnary op v with
  | none => rfl
  | some p => simp [hisInt p h]

theorem evalIntBinary_mapVal (π : BlockPerm) (op : BinOp) (v1 v2 : Val) :
    evalIntBinary op (mapVal π v1) (mapVal π v2) =
      (evalIntBinary op v1 v2).map (fun (rv, rt) => (mapVal π rv, rt)) := by
  have heq : evalIntBinary op (mapVal π v1) (mapVal π v2) = evalIntBinary op v1 v2 := by
    unfold evalIntBinary; simp [valAsInt?_mapVal]
  rw [heq]
  have hof : ∀ k z x, ofIntExact k z = some x → mapVal π x = x := by
    intro k z x hx
    unfold ofIntExact at hx
    split at hx
    · split at hx
      · cases hx; rfl
      · cases hx
    · cases hx; rfl
  have hisInt : ∀ p, evalIntBinary op v1 v2 = some p → mapVal π p.1 = p.1 := by
    intro p hp
    unfold evalIntBinary at hp
    rw [opt_bind_eq_some] at hp; obtain ⟨⟨k1, i1⟩, _, hp⟩ := hp
    rw [opt_bind_eq_some] at hp; obtain ⟨⟨k2, i2⟩, _, hp⟩ := hp
    cases op with
    | shl | shr =>
      rw [opt_guard_bind_eq_some] at hp; obtain ⟨_, hp⟩ := hp
      by_cases hsgn : k1.promote.signed = true
      · simp only [hsgn, ↓reduceIte] at hp
        split at hp
        · rw [opt_guard_bind_eq_some] at hp; obtain ⟨_, hp⟩ := hp
          rw [opt_bind_eq_some] at hp; obtain ⟨xv, hxv, hp⟩ := hp
          cases hp; exact hof _ _ _ hxv
        · cases hp; rfl
      · simp only [hsgn, Bool.false_eq_true, ↓reduceIte] at hp; cases hp; rfl
    | eq | ne | lt | le | gt | ge => cases hp; rfl
    | add | sub | mul =>
      dsimp only at hp
      rw [opt_bind_eq_some] at hp; obtain ⟨xv, hxv, hp⟩ := hp
      cases hp; exact hof _ _ _ hxv
    | div | mod =>
      dsimp only at hp
      rw [opt_bind_eq_some] at hp; obtain ⟨xv, hxv, hp⟩ := hp
      cases hp
      generalize hden : (if (k1.usualArith k2).signed = true
          then (BitVec.ofInt (k1.usualArith k2).bits i2).toInt
          else ((BitVec.ofInt (k1.usualArith k2).bits i2).toNat : Int)) = den at hxv
      by_cases h0 : (den == 0) = true
      · simp [h0] at hxv
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hxv
        exact hof _ _ _ hxv
    | bitAnd | bitOr | bitXor =>
      dsimp only at hp
      rw [opt_bind_eq_some] at hp; obtain ⟨xv, hxv, hp⟩ := hp
      cases hxv; cases hp; rfl
  cases h : evalIntBinary op v1 v2 with
  | none => rfl
  | some p => simp [hisInt p h]

theorem decodeInt_go_mapByte (π : BlockPerm) (acc sh : Nat) (bs : List MemByte) :
    Mem.decodeInt.go acc sh (bs.map (mapByte π)) = Mem.decodeInt.go acc sh bs := by
  induction bs generalizing acc sh with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;> simp [Mem.decodeInt.go, mapByte, ih]

theorem decodeInt_mapByte (π : BlockPerm) (k : IntKind) (bs : List MemByte) :
    Mem.decodeInt k (bs.map (mapByte π)) = Mem.decodeInt k bs := by
  unfold Mem.decodeInt
  simp [decodeInt_go_mapByte]

def mapDecodedPtr (π : BlockPerm) : Mem.DecodedPtr → Mem.DecodedPtr
  | .ptr b o origin => .ptr (π b) o origin
  | p => p

@[simp] theorem encodeNull_mapByte (π : BlockPerm) :
    Mem.encodeNull.map (mapByte π) = Mem.encodeNull := rfl

@[simp] theorem encodePtr_mapByte (π : BlockPerm) (b : BlockId) (o : Int64)
    (origin : Option PtrOrigin) :
    (Mem.encodePtr b o origin).map (mapByte π) = Mem.encodePtr (π b) o origin := rfl

@[simp] theorem encodeFnPtr_mapByte (π : BlockPerm) (s : String) :
    (Mem.encodeFnPtr s).map (mapByte π) = Mem.encodeFnPtr s := rfl

theorem decodePtr_mapByte (π : BlockPerm) (bs : List MemByte) :
    Mem.decodePtr (bs.map (mapByte π)) = (Mem.decodePtr bs).map (mapDecodedPtr π) := by
  have hfwd : ∀ (ρ : BlockPerm) (xs : List MemByte) (v : Mem.DecodedPtr),
      Mem.decodePtr xs = some v → Mem.decodePtr (xs.map (mapByte ρ)) = some (mapDecodedPtr ρ v) := by
    intro ρ xs v h
    cases v <;> rw [← encode_of_decodePtr h] <;> simp [mapDecodedPtr]
  have hinv_list : ∀ (ρ : BlockPerm) (xs : List MemByte),
      (xs.map (mapByte ρ)).map (mapByte ⟨ρ.invFun, ρ.toFun, ρ.right_inv, ρ.left_inv⟩) = xs := by
    intro ρ xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      cases hd <;> simp [mapByte, ρ.left_inv]
  cases h : Mem.decodePtr bs with
  | some v => exact hfwd π bs v h
  | none =>
    cases hr : Mem.decodePtr (bs.map (mapByte π)) with
    | none => rfl
    | some v' =>
      let πInv : BlockPerm := ⟨π.invFun, π.toFun, π.right_inv, π.left_inv⟩
      have hf := hfwd πInv (bs.map (mapByte π)) v' hr
      rw [hinv_list π bs, h] at hf
      cases hf

@[simp] theorem encodeInt_mapByte (π : BlockPerm) (k : IntKind) (v : BitVec k.bits) :
    (Mem.encodeInt k v).map (mapByte π) = Mem.encodeInt k v := by
  simp [Mem.encodeInt, List.map_map, Function.comp_def, mapByte]

theorem conflicts_mapModSet (π : BlockPerm) (ms : ModSet) (b : BlockId) (o : Int64) (n : Nat) :
    (mapModSet π ms).conflicts (π b) o n = ms.conflicts b o n := by
  induction ms with
  | nil => rfl
  | cons hd tl ih =>
    simp only [mapModSet, List.map_cons, ModSet.conflicts, List.any_cons, mapModEntry,
      BlockPerm.beq_eq]
    congr 1

theorem lookup_mapEnv (π : BlockPerm) (env : Env) (x : String) :
    (mapEnv π env).lookup x = (env.lookup x).map fun (b, ty) => (π b, ty) := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, b, ty⟩
    simp only [mapEnv, List.map_cons, List.lookup]
    split
    · rfl
    · exact ih

theorem exprType?_mapEnv (π : BlockPerm) (tags : TypeEnv) (env : Env)
    (fnProtos : String → Option FnSig) (e : CExpr) :
    exprType? tags (mapEnv π env) fnProtos e = exprType? tags env fnProtos e := by
  match e with
  | .var x =>
    simp only [exprType?, lookup_mapEnv]
    cases env.lookup x <;> rfl
  | .paren e1 | .unary _ e1 | .addrOf e1 | .deref e1 | .cast _ e1
  | .member e1 _ | .arrow e1 _ | .index e1 _ | .comma _ e1 | .assign _ e1 _
  | .incDec _ e1 | .call e1 _ | .cond _ e1 _ =>
    simp only [exprType?]
    try rw [exprType?_mapEnv π tags env fnProtos e1]
  | .binary op l r =>
    simp only [exprType?]
    rw [exprType?_mapEnv π tags env fnProtos l, exprType?_mapEnv π tags env fnProtos r]
  | .lit .. | .strLit .. | .bytesLit .. | .fltLit .. | .sizeOfTy .. | .sizeOfExpr ..
  | .logAnd .. | .logOr .. | .vaStart .. | .vaEnd .. | .vaArg .. | .stmtExpr ..
  | .blockE .. | .ifE .. | .asmE .. | .typesCompat .. | .compoundLit .. | .offsetOf .. => rfl

theorem subscriptBound_mapEnv (π : BlockPerm) (tags : TypeEnv) (env : Env)
    (protos : String → Option FnSig) (e : CExpr) :
    subscriptBound tags (mapEnv π env) protos e = subscriptBound tags env protos e := by
  simp only [subscriptBound, exprType?_mapEnv]

theorem MemSim.castVal {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {ty : CTy} {v cv : Val}
    (hc : Sem.castVal ms ty v = some cv) :
    Sem.castVal mr ty (mapVal π v) = some (mapVal π cv) := by
  unfold Sem.castVal at hc ⊢
  by_cases hvd : ty.unqual.isVoid = true
  · simp only [hvd, ↓reduceIte, Option.some.injEq] at hc ⊢; subst hc; rfl
  · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    cases hik : ty.unqual.intKind? with
    | some k =>
      simp only [hik] at hc ⊢
      cases v with
      | int k1 bv => simp only [Option.some.injEq] at hc; subst hc; rfl
      | null => simp only [Option.some.injEq] at hc; subst hc; rfl
      | ptr b off =>
        simp only [Option.map_eq_some_iff] at hc
        obtain ⟨a, ha, rfl⟩ := hc
        simp [mapVal, hsim.addrOf ha]
      | _ => cases hc
    | none =>
      simp only [hik] at hc ⊢
      cases hu : ty.unqual with
      | ptr _ =>
        cases v with
        | int _ bv =>
          simp only [hu, mapVal] at hc ⊢
          by_cases hz : (bv.toNat == 0) = true
          · simp only [hz, ↓reduceIte, Option.some.injEq] at hc ⊢; subst hc; rfl
          · simp [hz] at hc
        | null | ptr _ _ => simp only [hu, mapVal, Option.some.injEq] at hc ⊢; subst hc; rfl
        | _ => simp [hu] at hc
      | fnPtr _ _ _ =>
        cases v with
        | int _ bv =>
          simp only [hu, mapVal] at hc ⊢
          by_cases hz : (bv.toNat == 0) = true
          · simp only [hz, ↓reduceIte, Option.some.injEq] at hc ⊢; subst hc; rfl
          · simp [hz] at hc
        | null | fnPtr _ => simp only [hu, mapVal, Option.some.injEq] at hc ⊢; subst hc; rfl
        | _ => simp [hu] at hc
      | vaList =>
        cases v with
        | vaList f =>
          cases f <;> simp only [hu, mapVal, Option.some.injEq] at hc ⊢
          · cases hc
          · subst hc; rfl
        | _ => simp [hu] at hc
      | bool =>
        cases v with
        | int _ _ | null | ptr _ _ | fnPtr _ =>
          simp only [hu, Option.some.injEq] at hc ⊢; subst hc; rfl
        | _ => simp [hu] at hc
      | flt fk =>
        cases fk <;> cases v <;> simp only [hu, mapVal, Option.some.injEq] at hc ⊢ <;>
          try (cases hc; done)
        all_goals (subst hc; rfl)
      | _ => simp [hu] at hc

theorem MemSim.coerceCallArgs {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {ptys : List CTy} {va : Bool}
    {args : List (Val × CTy)} {coerced : List Val}
    (hc : Sem.coerceCallArgs ms ptys va args = some coerced) :
    Sem.coerceCallArgs mr ptys va (args.map fun (v, t) => (mapVal π v, t)) =
      some (coerced.map (mapVal π)) := by
  have hmapM : ∀ (ps : List CTy) (xs : List (Val × CTy)) (ys : List Val),
      (ps.zip xs).mapM (fun (pty, (v, _)) => Sem.castVal ms pty v) = some ys →
      (ps.zip (xs.map fun (v, t) => (mapVal π v, t))).mapM (fun (pty, (v, _)) => Sem.castVal mr pty v) =
        some (ys.map (mapVal π)) := by
    intro ps
    induction ps with
    | nil =>
      intro xs ys h
      simp only [List.zip_nil_left, List.mapM_nil, pure, Option.some.injEq] at h
      subst h; rfl
    | cons p ps' ih =>
      intro xs ys h
      cases xs with
      | nil =>
        simp only [List.zip_nil_right, List.mapM_nil, pure, Option.some.injEq] at h
        subst h; rfl
      | cons hd tl =>
        rcases hd with ⟨v, t⟩
        simp only [List.zip_cons_cons, List.map_cons, List.mapM_cons] at h ⊢
        rw [opt_bind_eq_some] at h
        obtain ⟨cv, h1, h⟩ := h
        rw [hsim.castVal h1, opt_bind_some]
        rw [opt_bind_eq_some] at h
        obtain ⟨ys', h2, h⟩ := h
        rw [ih tl ys' h2, opt_bind_some]
        cases h; rfl
  unfold Sem.coerceCallArgs at hc ⊢
  cases va with
  | true =>
    simp only [↓reduceIte] at hc ⊢
    rw [opt_guard_bind_eq_some] at hc
    obtain ⟨hle, hc⟩ := hc
    have hle' : ptys.length ≤ (args.map fun (v, t) => (mapVal π v, t)).length := by
      rw [List.length_map]; exact hle
    rw [opt_guard_true hle', opt_bind_some]
    rw [opt_bind_eq_some] at hc
    obtain ⟨fixed, hm, hc⟩ := hc
    cases hc
    have htake : (args.map fun (v, t) => (mapVal π v, t)).take ptys.length =
        (args.take ptys.length).map fun (v, t) => (mapVal π v, t) := by simp [List.map_take]
    have hdrop : (args.map fun (v, t) => (mapVal π v, t)).drop ptys.length =
        (args.drop ptys.length).map fun (v, t) => (mapVal π v, t) := by simp [List.map_drop]
    rw [htake, hmapM _ _ _ hm, opt_bind_some, hdrop]
    simp only [pure, Option.some.injEq, List.map_append, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left (fun p _ => ?_)
    rcases p with ⟨v, t⟩; exact promoteVariadicArg_mapVal π v
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [opt_guard_bind_eq_some] at hc
    obtain ⟨heq, hc⟩ := hc
    have heq' : ((args.map fun (v, t) => (mapVal π v, t)).length == ptys.length) = true := by
      rw [List.length_map]; exact heq
    rw [opt_guard_true heq', opt_bind_some]
    exact hmapM _ _ _ hc

theorem MemSim.readVal {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {tags : TypeEnv} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hr : Sem.readVal tags ms b off ty = some v) :
    Sem.readVal tags mr (π b) off ty = some (mapVal π v) := by
  unfold Sem.readVal at hr ⊢
  cases hu : ty.unqual with
  | array _ _ =>
    simp only [hu, pure, Pure.pure, Option.some.injEq] at hr ⊢; subst hr; rfl
  | int _ | enumTy _ _ =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨k, hk, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨blk, hb, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hal, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bv, hd, hr⟩ := hr
    cases hr
    obtain ⟨_, hrb⟩ := hsim.blocks_some hb
    have hal' : Mem.isAligned (mapBlock π blk) off k.align = true := hal
    rw [hk, opt_bind_some, hrb, opt_bind_some, opt_guard_true hal', opt_bind_some,
      hsim.readBytes hrb', opt_bind_some, decodeInt_mapByte, hd, opt_bind_some]; rfl
  | ptr _ =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨blk, hb, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hal, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨pv, hd, hr⟩ := hr
    obtain ⟨_, hrb⟩ := hsim.blocks_some hb
    have hal' : Mem.isAligned (mapBlock π blk) off 8 = true := hal
    rw [hrb, opt_bind_some, opt_guard_true hal', opt_bind_some,
      hsim.readBytes hrb', opt_bind_some, decodePtr_mapByte, hd, Option.map_some, opt_bind_some]
    cases pv <;> simp only [mapDecodedPtr, pure, Pure.pure, Option.some.injEq] at hr ⊢ <;> (try cases hr) <;> rfl
  | fnPtr _ _ _ =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨blk, hb, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hal, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨pv, hd, hr⟩ := hr
    obtain ⟨_, hrb⟩ := hsim.blocks_some hb
    have hal' : Mem.isAligned (mapBlock π blk) off 8 = true := hal
    rw [hrb, opt_bind_some, opt_guard_true hal', opt_bind_some,
      hsim.readBytes hrb', opt_bind_some, decodePtr_mapByte, hd, Option.map_some, opt_bind_some]
    cases pv <;> simp only [mapDecodedPtr, pure, Pure.pure, Option.some.injEq] at hr ⊢ <;> (try cases hr) <;> rfl
  | vaList =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨h1, hr⟩ := hr
    cases hr
    have hall : ∀ xs : List MemByte, (xs.map (mapByte π)).all (· == .byte 1) = xs.all (· == .byte 1) := by
      intro xs; induction xs with
      | nil => rfl
      | cons x tl ih =>
        simp only [List.map_cons, List.all_cons, ih]
        cases x <;> rfl
    rw [hsim.readBytes hrb', opt_bind_some, hall bs, opt_guard_true h1, opt_bind_some]; rfl
  | bool =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bv, hd, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hle, hr⟩ := hr
    cases hr
    rw [hsim.readBytes hrb', opt_bind_some, decodeInt_mapByte, hd, opt_bind_some,
      opt_guard_true hle, opt_bind_some]; rfl
  | bitField base w sh =>
    simp only [hu] at hr ⊢
    have hbfv : ∀ raw, bitFieldVal base w raw = some v → mapVal π v = v := by
      intro raw hbv
      unfold bitFieldVal at hbv
      have hbody : ∀ k : IntKind,
          (guard (0 < w ∧ w ≤ k.bits) >>= fun _ =>
            let v' : Int := if k.signed && 2 ^ (w - 1) ≤ raw then (raw : Int) - 2 ^ w else raw
            pure (ofIntCast (if k.bits ≤ 32 ∧ (w < 32 ∨ k.signed) then .i32 else k) v')) = some v →
          mapVal π v = v := by
        intro k hb
        rw [opt_guard_bind_eq_some] at hb; obtain ⟨_, hb⟩ := hb; cases hb; rfl
      cases hbu : base.unqual with
      | bool =>
        simp only [hbu, ↓reduceIte, opt_bind_some] at hbv
        exact hbody .u8 hbv
      | _ =>
        simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hbv
        rw [opt_bind_eq_some] at hbv; obtain ⟨k, _, hbv⟩ := hbv
        exact hbody k hbv
    have hbody : ∀ k : IntKind,
        (guard (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits) >>= fun _ =>
          ms.readBytes b off ((sh + w + 7) / 8) >>= fun bs =>
          Mem.decodeInt.go 0 0 bs >>= fun raw =>
          bitFieldVal base w (fieldBits raw w sh)) = some v →
        (guard (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits) >>= fun _ =>
          mr.readBytes (π b) off ((sh + w + 7) / 8) >>= fun bs =>
          Mem.decodeInt.go 0 0 bs >>= fun raw =>
          bitFieldVal base w (fieldBits raw w sh)) = some (mapVal π v) := by
      intro k hb
      rw [opt_guard_bind_eq_some] at hb; obtain ⟨hg, hb⟩ := hb
      rw [opt_bind_eq_some] at hb; obtain ⟨bs, hrb', hb⟩ := hb
      rw [opt_bind_eq_some] at hb; obtain ⟨raw, hd, hb⟩ := hb
      rw [opt_guard_true hg, opt_bind_some, hsim.readBytes hrb', opt_bind_some,
        decodeInt_go_mapByte, hd, opt_bind_some, hbfv _ hb]
      exact hb
    cases hbu : base.unqual with
    | bool =>
      simp only [hbu, ↓reduceIte, opt_bind_some] at hr ⊢
      exact hbody .u8 hr
    | _ =>
      simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      rw [opt_bind_eq_some] at hr; obtain ⟨k, hk, hr⟩ := hr
      rw [hk, opt_bind_some]; exact hbody k hr
  | flt fk =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨ik, hik, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨blk, hb, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hal, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bv, hd, hr⟩ := hr
    cases hr
    obtain ⟨_, hrb⟩ := hsim.blocks_some hb
    have hal' : Mem.isAligned (mapBlock π blk) off ik.align = true := hal
    rw [hik, opt_bind_some, hrb, opt_bind_some, opt_guard_true hal', opt_bind_some,
      hsim.readBytes hrb', opt_bind_some, decodeInt_mapByte, hd, opt_bind_some]; rfl
  | _ => simp [hu] at hr

theorem MemSim.writeVal {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    (hsim : MemSim π hidden ms mr) {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hw : Sem.writeVal ms b off ty v = some ms') :
    ∃ mr', Sem.writeVal mr (π b) off ty (mapVal π v) = some mr' ∧
      MemSim π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  unfold Sem.writeVal at hw ⊢
  rw [opt_guard_bind_eq_some] at hw; obtain ⟨hnc, hw⟩ := hw
  rw [opt_bind_eq_some] at hw; obtain ⟨blk, hb, hw⟩ := hw
  obtain ⟨_, hrb⟩ := hsim.blocks_some hb
  rw [opt_guard_true hnc, opt_bind_some, hrb, opt_bind_some]
  cases hu : ty.unqual with
  | int _ | enumTy _ _ =>
    simp only [hu] at hw ⊢
    rw [opt_bind_eq_some] at hw; obtain ⟨k, hk, hw⟩ := hw
    rw [opt_guard_bind_eq_some] at hw; obtain ⟨hal, hw⟩ := hw
    rw [opt_bind_eq_some] at hw; obtain ⟨⟨ik, iv⟩, hv, hw⟩ := hw
    have hal' : Mem.isAligned (mapBlock π blk) off k.align = true := hal
    rw [hk, opt_bind_some, opt_guard_true hal', opt_bind_some, valAsInt?_mapVal, hv, opt_bind_some]
    obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
    rw [encodeInt_mapByte] at hwr'
    exact ⟨mr', hwr', hrest⟩
  | ptr _ =>
    simp only [hu] at hw ⊢
    rw [opt_guard_bind_eq_some] at hw; obtain ⟨hal, hw⟩ := hw
    have hal' : Mem.isAligned (mapBlock π blk) off 8 = true := hal
    rw [opt_guard_true hal', opt_bind_some]
    cases v with
    | null =>
      obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
      exact ⟨mr', hwr', hrest⟩
    | ptr pb poff =>
      obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
      rw [encodePtr_mapByte] at hwr'
      exact ⟨mr', hwr', hrest⟩
    | int _ bv =>
      by_cases hz : (bv.toNat == 0) = true
      · simp only [hz, ↓reduceIte, mapVal] at hw ⊢
        obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
        exact ⟨mr', hwr', hrest⟩
      · simp [hz] at hw
    | _ => simp at hw
  | fnPtr _ _ _ =>
    simp only [hu] at hw ⊢
    rw [opt_guard_bind_eq_some] at hw; obtain ⟨hal, hw⟩ := hw
    have hal' : Mem.isAligned (mapBlock π blk) off 8 = true := hal
    rw [opt_guard_true hal', opt_bind_some]
    cases v with
    | null =>
      obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
      exact ⟨mr', hwr', hrest⟩
    | fnPtr s =>
      obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
      rw [encodeFnPtr_mapByte] at hwr'
      exact ⟨mr', hwr', hrest⟩
    | int _ bv =>
      by_cases hz : (bv.toNat == 0) = true
      · simp only [hz, ↓reduceIte, mapVal] at hw ⊢
        obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
        exact ⟨mr', hwr', hrest⟩
      · simp [hz] at hw
    | _ => simp at hw
  | vaList =>
    simp only [hu] at hw ⊢
    cases v with
    | vaList flag =>
      cases flag with
      | false => simp at hw
      | true =>
        obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
        simpa [List.map_replicate, mapByte] using ⟨mr', hwr', hrest⟩
    | _ => simp at hw
  | bool =>
    simp only [hu] at hw ⊢
    rw [opt_bind_eq_some] at hw; obtain ⟨⟨ik, iv⟩, hv, hw⟩ := hw
    rw [valAsInt?_mapVal, hv, opt_bind_some]
    obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
    rw [encodeInt_mapByte] at hwr'
    exact ⟨mr', hwr', hrest⟩
  | bitField base w sh =>
    simp only [hu] at hw ⊢
    have hebf : ∀ raw, encodedBitField ms b off base w sh v = some raw →
        encodedBitField mr (π b) off base w sh (mapVal π v) = some raw := by
      intro raw he
      unfold encodedBitField at he ⊢
      have hbody : ∀ k : IntKind,
          (guard (!base.isConst && decide (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits)) >>= fun _ =>
            valAsInt? v >>= fun (_, iv) =>
            ms.readBytes b off ((sh + w + 7) / 8) >>= fun bs =>
            Mem.decodeInt.go 0 0 bs >>= fun oldRaw =>
            pure (replaceFieldBits oldRaw w sh (bitFieldBits base w iv))) = some raw →
          (guard (!base.isConst && decide (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits)) >>= fun _ =>
            valAsInt? (mapVal π v) >>= fun (_, iv) =>
            mr.readBytes (π b) off ((sh + w + 7) / 8) >>= fun bs =>
            Mem.decodeInt.go 0 0 bs >>= fun oldRaw =>
            pure (replaceFieldBits oldRaw w sh (bitFieldBits base w iv))) = some raw := by
        intro k hb
        rw [opt_guard_bind_eq_some] at hb; obtain ⟨hg, hb⟩ := hb
        rw [opt_bind_eq_some] at hb; obtain ⟨⟨ik, iv⟩, hv, hb⟩ := hb
        rw [opt_bind_eq_some] at hb; obtain ⟨bs, hrb', hb⟩ := hb
        rw [opt_bind_eq_some] at hb; obtain ⟨oldRaw, hd, hb⟩ := hb
        simp only [guard, hg, ↓reduceIte, opt_bind_some, valAsInt?_mapVal, hv,
          hsim.readBytes hrb', decodeInt_go_mapByte, hd]
        exact hb
      cases hbu : base.unqual with
      | bool =>
        simp only [hbu, ↓reduceIte, opt_bind_some] at he ⊢
        exact hbody .u8 he
      | _ =>
        simp only [hbu, Bool.false_eq_true, ↓reduceIte] at he ⊢
        rw [opt_bind_eq_some] at he; obtain ⟨k, hk, he⟩ := he
        rw [hk, opt_bind_some]; exact hbody k he
    rw [opt_bind_eq_some] at hw; obtain ⟨raw, he, hw⟩ := hw
    rw [hebf raw he, opt_bind_some]
    obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
    have hmb : ((List.range ((sh + w + 7) / 8)).map fun i =>
        MemByte.byte (UInt8.ofNat (raw >>> (8 * i)))).map (mapByte π) =
        (List.range ((sh + w + 7) / 8)).map fun i =>
          MemByte.byte (UInt8.ofNat (raw >>> (8 * i))) := by
      simp [List.map_map, Function.comp_def, mapByte]
    rw [hmb] at hwr'
    exact ⟨mr', hwr', hrest⟩
  | flt fk =>
    simp only [hu] at hw ⊢
    rw [opt_bind_eq_some] at hw; obtain ⟨ik, hik, hw⟩ := hw
    rw [opt_guard_bind_eq_some] at hw; obtain ⟨hal, hw⟩ := hw
    rw [opt_bind_eq_some] at hw; obtain ⟨⟨_, iv⟩, hv, hw⟩ := hw
    have hal' : Mem.isAligned (mapBlock π blk) off ik.align = true := hal
    rw [hik, opt_bind_some, opt_guard_true hal', opt_bind_some, valAsInt?_mapVal, hv, opt_bind_some]
    obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
    rw [encodeInt_mapByte] at hwr'
    exact ⟨mr', hwr', hrest⟩
  | _ => simp [hu] at hw

theorem MemSim.evalPtrAdd {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {cfg : PointerConfig} {tags : TypeEnv}
    {p res : Val} {el : CTy} {idx : Int}
    (h : Sem.evalPtrAdd cfg tags ms p el idx = some res) :
    Sem.evalPtrAdd cfg tags mr (mapVal π p) el idx = some (mapVal π res) := by
  unfold Sem.evalPtrAdd at h ⊢
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [hz, ↓reduceIte] at h ⊢
    cases p <;> simp only [mapVal, Option.some.injEq] at h ⊢ <;> (try cases h) <;> rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases p with
    | ptr b off =>
      rw [opt_bind_eq_some] at h; obtain ⟨blk, hb, h⟩ := h
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hg, h⟩ := h
      cases h
      obtain ⟨_, hrb⟩ := hsim.blocks_some hb
      simp only [mapVal]
      rw [hrb, opt_bind_some]
      rw [opt_guard_bind_eq_some]
      exact ⟨hg, rfl⟩
    | _ => cases h

theorem MemSim.evalSubscript {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {cfg : PointerConfig} {tags : TypeEnv}
    {p res : Val} {el : CTy} {idx : Int} {bound : SubscriptBound} {address : Bool}
    (h : evalSubscript cfg tags ms p el idx bound address = some res) :
    evalSubscript cfg tags mr (mapVal π p) el idx bound address = some (mapVal π res) := by
  cases bound with
  | allocation => exact hsim.evalPtrAdd h
  | unknown => cases h
  | elements n =>
    simp only [Sem.evalSubscript] at h ⊢
    split at h
    next ok => simp only [ok, ↓reduceIte]; exact hsim.evalPtrAdd h
    next => cases h

theorem MemSim.evalPtrDiff {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {cfg : PointerConfig} {tags : TypeEnv}
    {p q res : Val} {el : CTy}
    (h : Sem.evalPtrDiff cfg tags ms p q el = some res) :
    Sem.evalPtrDiff cfg tags mr (mapVal π p) (mapVal π q) el = some (mapVal π res) := by
  unfold Sem.evalPtrDiff at h ⊢
  cases p with
  | null =>
    cases q with
    | null =>
      simp only [mapVal] at h ⊢
      by_cases ha : cfg.allowNullDiffNull = true
      · simp only [ha, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; rfl
      · simp [ha] at h
    | _ => cases h
  | ptr b1 o1 =>
    cases q with
    | ptr b2 o2 =>
      rw [opt_guard_bind_eq_some] at h; obtain ⟨h12, h⟩ := h
      rw [opt_bind_eq_some] at h; obtain ⟨blk, hb, h⟩ := h
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hg1, h⟩ := h
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hg2, h⟩ := h
      have hmv : mapVal π res = res := by
        unfold ofIntExact at h
        split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h; rfl
      obtain ⟨_, hrb⟩ := hsim.blocks_some hb
      rw [hmv]
      simp only [mapVal, BlockPerm.beq_eq]
      rw [opt_guard_true h12, opt_bind_some, hrb, opt_bind_some]
      rw [opt_guard_bind_eq_some]; refine ⟨hg1, ?_⟩
      rw [opt_guard_bind_eq_some]; exact ⟨hg2, h⟩
    | _ => cases h
  | _ => cases h

theorem MemSim.evalPtrCmp {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {op : BinOp} {p q res : Val}
    (h : Sem.evalPtrCmp ms op p q = some res) :
    Sem.evalPtrCmp mr op (mapVal π p) (mapVal π q) = some (mapVal π res) := by
  unfold Sem.evalPtrCmp at h ⊢
  cases op with
  | eq | ne =>
    have hmv : mapVal π res = res := by
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
    rw [hmv]
    cases p <;> cases q <;> simp [mapVal, BlockPerm.beq_eq] at h ⊢ <;> exact h
  | lt | le | gt | ge =>
    cases p with
    | ptr b1 o1 =>
      cases q with
      | ptr b2 o2 =>
        rw [opt_guard_bind_eq_some] at h; obtain ⟨h12, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨blk, hb, h⟩ := h
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hg, h⟩ := h
        cases h
        obtain ⟨_, hrb⟩ := hsim.blocks_some hb
        have h12' : (π b1 == π b2) = true := by rw [BlockPerm.beq_eq]; exact h12
        simp only [mapVal]
        rw [opt_guard_true h12', opt_bind_some, hrb, opt_bind_some]
        rw [opt_guard_bind_eq_some]; exact ⟨hg, rfl⟩
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem MemSim.applyBinary {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {cfg : PointerConfig} {tags : TypeEnv}
    {op : BinOp} {v1 v2 rv : Val} {t1 t2 rt : CTy}
    (h : Sem.applyBinary cfg tags ms op v1 t1 v2 t2 = some (rv, rt)) :
    Sem.applyBinary cfg tags mr op (mapVal π v1) t1 (mapVal π v2) t2 = some (mapVal π rv, rt) := by
  revert h
  unfold Sem.applyBinary
  dsimp only
  suffices hmain : ∀ c : Bool,
      (if c = true then
        match op with
        | .add =>
          if t1.isPtr then match t1.unqual, valAsInt? v2 with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags ms v1 el idx).map (·, t1.unqual) | _, _ => none
          else match t2.unqual, valAsInt? v1 with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags ms v2 el idx).map (·, t2.unqual) | _, _ => none
        | .sub =>
          if t1.isPtr && t2.isPtr then match t1.unqual with
            | .ptr el => (Sem.evalPtrDiff cfg tags ms v1 v2 el).map (·, .int .i64) | _ => none
          else if t1.isPtr then match t1.unqual, valAsInt? v2 with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags ms v1 el (-idx)).map (·, t1.unqual) | _, _ => none
          else none
        | .eq | .ne | .lt | .le | .gt | .ge => (Sem.evalPtrCmp ms op v1 v2).map (·, .int .i32)
        | _ => none
      else evalIntBinary op v1 v2) = some (rv, rt) →
      (if c = true then
        match op with
        | .add =>
          if t1.isPtr then match t1.unqual, valAsInt? (mapVal π v2) with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags mr (mapVal π v1) el idx).map (·, t1.unqual) | _, _ => none
          else match t2.unqual, valAsInt? (mapVal π v1) with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags mr (mapVal π v2) el idx).map (·, t2.unqual) | _, _ => none
        | .sub =>
          if t1.isPtr && t2.isPtr then match t1.unqual with
            | .ptr el => (Sem.evalPtrDiff cfg tags mr (mapVal π v1) (mapVal π v2) el).map (·, .int .i64) | _ => none
          else if t1.isPtr then match t1.unqual, valAsInt? (mapVal π v2) with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags mr (mapVal π v1) el (-idx)).map (·, t1.unqual) | _, _ => none
          else none
        | .eq | .ne | .lt | .le | .gt | .ge => (Sem.evalPtrCmp mr op (mapVal π v1) (mapVal π v2)).map (·, .int .i32)
        | _ => none
      else evalIntBinary op (mapVal π v1) (mapVal π v2)) = some (mapVal π rv, rt) from hmain _
  intro c hc
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [evalIntBinary_mapVal, hc]; rfl
  | true =>
    simp only [↓reduceIte] at hc ⊢
    cases op with
    | add =>
      by_cases ht1 : t1.isPtr = true
      · simp only [ht1, ↓reduceIte] at hc ⊢
        cases hu : t1.unqual <;> simp only [hu] at hc ⊢
        all_goals try cases hc
        rw [valAsInt?_mapVal]
        cases hv2 : valAsInt? v2 with
        | none => rw [hv2] at hc; cases hc
        | some pr =>
          simp only [hv2, Option.map_eq_some_iff] at hc ⊢
          obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
          exact ⟨mapVal π rv, hsim.evalPtrAdd hres, rfl⟩
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        cases hu : t2.unqual <;> simp only [hu] at hc ⊢
        all_goals try cases hc
        rw [valAsInt?_mapVal]
        cases hv1 : valAsInt? v1 with
        | none => rw [hv1] at hc; cases hc
        | some pr =>
          simp only [hv1, Option.map_eq_some_iff] at hc ⊢
          obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
          exact ⟨mapVal π rv, hsim.evalPtrAdd hres, rfl⟩
    | sub =>
      by_cases ht12 : (t1.isPtr && t2.isPtr) = true
      · simp only [ht12, ↓reduceIte] at hc ⊢
        cases hu : t1.unqual <;> simp only [hu] at hc ⊢
        all_goals try cases hc
        simp only [Option.map_eq_some_iff] at hc ⊢
        obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
        exact ⟨mapVal π rv, hsim.evalPtrDiff hres, rfl⟩
      · simp only [ht12, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        by_cases ht1 : t1.isPtr = true
        · simp only [ht1, ↓reduceIte] at hc ⊢
          cases hu : t1.unqual <;> simp only [hu] at hc ⊢
          all_goals try cases hc
          rw [valAsInt?_mapVal]
          cases hv2 : valAsInt? v2 with
          | none => rw [hv2] at hc; cases hc
          | some pr =>
            simp only [hv2, Option.map_eq_some_iff] at hc ⊢
            obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
            exact ⟨mapVal π rv, hsim.evalPtrAdd hres, rfl⟩
        · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
    | eq | ne | lt | le | gt | ge =>
      simp only [Option.map_eq_some_iff] at hc ⊢
      obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
      exact ⟨mapVal π rv, hsim.evalPtrCmp hres, rfl⟩
    | _ => cases hc

theorem MemSim.readPlace {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {tags : TypeEnv} {mods : ModSet} {w : Want}
    {b : BlockId} {off : Int64} {ty : CTy} {res : ExprRes}
    (h : Sem.readPlace tags ms mods w b off ty = some res) :
    Sem.readPlace tags mr (mapModSet π mods) w (π b) off ty = some (mapExprRes π res) := by
  unfold Sem.readPlace at h ⊢
  cases w with
  | lval => simp only [Option.some.injEq] at h; subst h; rfl
  | rval =>
    cases hu : ty.unqual with
    | array _ _ => simp only [hu, Option.some.injEq] at h ⊢; subst h; rfl
    | structTy _ | unionTy _ | anonStruct _ | anonUnion _ =>
      simp only [hu] at h ⊢
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hc, h⟩ := h
      rw [conflicts_mapModSet, opt_guard_true hc, opt_bind_some]
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨bs, hbs, rfl⟩ := h
      exact ⟨bs.map (mapByte π), hsim.readBytes hbs, rfl⟩
    | _ =>
      simp only [hu] at h ⊢
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hc, h⟩ := h
      rw [conflicts_mapModSet, opt_guard_true hc, opt_bind_some]
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨mapVal π v, hsim.readVal hv, rfl⟩

theorem MemSim.selectionOrigin {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {tags : TypeEnv} {w : Want} {address : Bool}
    {b : BlockId} {off : Int64} {ty : CTy} {parent origin : Option PtrOrigin} {field : Option String}
    (h : Sem.selectionOrigin tags ms w address b off ty parent field = some origin) :
    Sem.selectionOrigin tags mr w address (π b) off ty parent field = some origin := by
  unfold Sem.selectionOrigin at h ⊢
  rw [opt_guard_bind_eq_some] at h ⊢
  obtain ⟨hcover, h⟩ := h
  refine ⟨hcover, ?_⟩
  split at h
  · rename_i hfast
    simpa only [hfast, ↓reduceIte] using h
  · rename_i hslow
    rw [ite_eq_right hslow]
    cases hu : ty.unqual <;> rw [hu] at h <;> try exact h
    rename_i len
    cases len with
    | some n => exact h
    | none =>
      rw [opt_bind_eq_some] at h ⊢
      obtain ⟨blk, hb, h⟩ := h
      exact ⟨mapBlock π blk, (hsim.blocks_some hb).2, h⟩

theorem MemSim.readSelection {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {tags : TypeEnv} {mods : ModSet} {w : Want} {fs : List ExprFrame}
    {b : BlockId} {off : Int64} {ty : CTy} {parent : Option PtrOrigin} {field : Option String} {res : ExprRes}
    (h : Sem.readSelection tags ms mods w fs b off ty parent field = some res) :
    Sem.readSelection tags mr (mapModSet π mods) w (fs.map (mapExprFrame π)) (π b) off ty parent field =
      some (mapExprRes π res) := by
  unfold Sem.readSelection at h ⊢
  rw [subscriptAddress_map, opt_bind_eq_some] at ⊢
  rw [opt_bind_eq_some] at h
  obtain ⟨origin, ho, h⟩ := h
  refine ⟨origin, hsim.selectionOrigin ho, ?_⟩
  split at h <;> rename_i hw
  · rw [ite_eq_left hw]
    cases h; rfl
  · rw [ite_eq_right hw]
    split at h <;> rename_i ht
    · rw [ite_eq_left ht]
      cases h; rfl
    · rw [ite_eq_right ht]
      exact hsim.readPlace h

theorem MemSim.writePlace {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    (hsim : MemSim π hidden ms mr) {tags : TypeEnv} {b : BlockId} {off : Int64} {ty : CTy}
    {rv res : ExprRes}
    (h : Sem.writePlace tags ms b off ty rv = some (res, ms')) :
    ∃ mr', Sem.writePlace tags mr (π b) off ty (mapExprRes π rv) = some (mapExprRes π res, mr') ∧
      MemSim π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  unfold Sem.writePlace at h ⊢
  cases rv with
  | lval _ _ _ => cases h
  | structVal bs sty =>
    simp only [mapExprRes, List.length_map]
    by_cases hlen : (bs.length == sizeofTy tags ty) = true
    · simp only [hlen, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
      obtain ⟨m1, hw, hpair⟩ := h; cases hpair
      obtain ⟨mr', hwr', hrest⟩ := hsim.writeBytes hw
      exact ⟨mr', ⟨mr', hwr', rfl⟩, hrest⟩
    · simp [hlen] at h
  | rval v rty =>
    simp only [mapExprRes] at h ⊢
    have hfinish : ∀ cv,
        (Sem.writeVal ms b off ty cv >>= fun m' => pure (ExprRes.rval cv ty, m')) = some (res, ms') →
        ∃ mr', (Sem.writeVal mr (π b) off ty (mapVal π cv) >>= fun m' =>
          pure (ExprRes.rval (mapVal π cv) ty, m')) = some (mapExprRes π res, mr') ∧
          MemSim π hidden ms' mr' ∧
          (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
          (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
          mr'.nextBlock = mr.nextBlock := by
      intro cv h0
      rw [opt_bind_eq_some] at h0; obtain ⟨m1, hw, h0⟩ := h0
      cases h0
      obtain ⟨mr', hwr', hrest⟩ := hsim.writeVal hw
      exact ⟨mr', by rw [hwr', opt_bind_some]; rfl, hrest⟩
    cases hu : ty.unqual with
    | int _ | enumTy _ _ | ptr _ | fnPtr _ _ _ | bool | flt _ =>
      simp only [hu] at h ⊢
      rw [opt_bind_eq_some] at h; obtain ⟨cv, hc, h⟩ := h
      obtain ⟨mr', hmr', hrest⟩ := hfinish cv h
      exact ⟨mr', by rw [hsim.castVal hc, opt_bind_some]; exact hmr', hrest⟩
    | bitField base w _ =>
      simp only [hu] at h ⊢
      rw [opt_bind_eq_some] at h; obtain ⟨cv, hc, h⟩ := h
      have hmv : mapVal π cv = cv := by
        cases hv : valAsInt? v with
        | none => rw [hv] at hc; cases hc
        | some p =>
          rw [hv] at hc; dsimp only [Option.bind] at hc
          unfold bitFieldVal at hc
          have hbody : ∀ k : IntKind,
              (guard (0 < w ∧ w ≤ k.bits) >>= fun _ =>
                let v' : Int := if k.signed && 2 ^ (w - 1) ≤ bitFieldBits base w p.2
                  then (bitFieldBits base w p.2 : Int) - 2 ^ w else bitFieldBits base w p.2
                pure (ofIntCast (if k.bits ≤ 32 ∧ (w < 32 ∨ k.signed) then .i32 else k) v')) = some cv →
              mapVal π cv = cv := by
            intro k hb; rw [opt_guard_bind_eq_some] at hb; obtain ⟨_, hb⟩ := hb; cases hb; rfl
          cases hbu : base.unqual with
          | bool =>
            simp only [hbu, ↓reduceIte, opt_bind_some] at hc
            exact hbody .u8 hc
          | _ =>
            simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hc
            rw [opt_bind_eq_some] at hc; obtain ⟨k, _, hc⟩ := hc; exact hbody k hc
      obtain ⟨mr', hmr', hrest⟩ := hfinish cv h
      refine ⟨mr', ?_, hrest⟩
      rw [valAsInt?_mapVal, hc, opt_bind_some, ← hmv]; exact hmr'
    | _ =>
      simp only [hu] at h ⊢
      exact hfinish v h

/-! ## 5. `stepExprPure` and `stepDet` Equivariance -/

private theorem spliceBytes_mapByte (π : BlockPerm) (buf : List MemByte) (off : Nat) (bs : List MemByte) :
    Sem.spliceBytes (buf.map (mapByte π)) off (bs.map (mapByte π)) =
      (Sem.spliceBytes buf off bs).map (List.map (mapByte π)) := by
  unfold Sem.spliceBytes
  simp only [List.length_map]
  split
  · simp [List.map_append, List.map_take, List.map_drop]
  · rfl

private theorem MemSim.encodeResBytes {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : MemSim π hidden ms mr) {tags : TypeEnv} {buf buf' : List MemByte} {off : Nat}
    {ty : CTy} {rv : ExprRes}
    (he : Sem.encodeResBytes tags ms buf off ty rv = some buf') :
    Sem.encodeResBytes tags mr (buf.map (mapByte π)) off ty (mapExprRes π rv) =
      some (buf'.map (mapByte π)) := by
  unfold Sem.encodeResBytes at he ⊢
  cases rv with
  | lval _ _ _ => cases he
  | structVal bs _ =>
    simp only [mapExprRes, List.length_map] at he ⊢
    split at he
    · rename_i hlen; simp only [hlen, ↓reduceIte, spliceBytes_mapByte, he, Option.map_some]
    · cases he
  | rval v _ =>
    simp only [mapExprRes] at he ⊢
    rw [Option.bind_eq_some_iff] at he ⊢
    obtain ⟨bs, hbs, hsp⟩ := he
    refine ⟨bs.map (mapByte π), ?_, by rw [spliceBytes_mapByte, hsp]; rfl⟩
    cases hu : ty.unqual with
    | int _ | enumTy _ _ =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨k, hk, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨cv, hc, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨⟨_, iv⟩, hv, hbs⟩ := hbs; cases hbs
      rw [hk, opt_bind_some, hsim.castVal hc, opt_bind_some, valAsInt?_mapVal, hv, opt_bind_some]
      exact congrArg Option.some (Eq.symm (encodeInt_mapByte ..))
    | ptr _ =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨cv, hc, hbs⟩ := hbs
      rw [hsim.castVal hc, opt_bind_some]
      cases cv with
      | null => cases hbs; rfl
      | ptr pb po => cases hbs; exact congrArg Option.some (Eq.symm (encodePtr_mapByte ..))
      | _ => cases hbs
    | fnPtr _ _ _ =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨cv, hc, hbs⟩ := hbs
      rw [hsim.castVal hc, opt_bind_some]
      cases cv with
      | null => cases hbs; rfl
      | fnPtr s => cases hbs; exact congrArg Option.some (Eq.symm (encodeFnPtr_mapByte ..))
      | _ => cases hbs
    | bool =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨⟨_, iv⟩, hv, hbs⟩ := hbs; cases hbs
      rw [valAsInt?_mapVal, hv, opt_bind_some]
      exact congrArg Option.some (Eq.symm (encodeInt_mapByte ..))
    | flt k =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨ik, hik, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨⟨_, iv⟩, hv, hbs⟩ := hbs; cases hbs
      rw [hik, opt_bind_some, valAsInt?_mapVal, hv, opt_bind_some]
      exact congrArg Option.some (Eq.symm (encodeInt_mapByte ..))
    | vaList =>
      simp only [hu] at hbs ⊢
      cases v with
      | vaList f =>
        cases f <;> simp only [mapVal] at hbs ⊢
        · cases hbs
        · cases hbs; simp [mapByte]
      | _ => simp at hbs
    | bitField base w sh =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨k, hk, hbs⟩ := hbs
      rw [opt_guard_bind_eq_some] at hbs; obtain ⟨hg1, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨⟨_, iv⟩, hv, hbs⟩ := hbs
      rw [opt_guard_bind_eq_some] at hbs; obtain ⟨hg2, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨oldRaw, hd, hbs⟩ := hbs; cases hbs
      have hslice : ((buf.map (mapByte π)).drop off).take ((sh + w + 7) / 8) =
          ((buf.drop off).take ((sh + w + 7) / 8)).map (mapByte π) := by
        simp [List.map_drop, List.map_take]
      have hlen : (buf.map (mapByte π)).length = buf.length := List.length_map ..
      rw [hk, opt_bind_some, opt_guard_true hg1, opt_bind_some, valAsInt?_mapVal, hv,
        opt_bind_some, hlen, opt_guard_true hg2, opt_bind_some, hslice,
        decodeInt_go_mapByte, hd, opt_bind_some]
      simp [List.map_map, Function.comp_def, mapByte]
    | _ => simp [hu] at hbs

private theorem stepCompInit_map (π : BlockPerm) (ty : CTy) (buf : List MemByte)
    (fs : List ExprFrame) (ms mr : Mem) (mods : ModSet)
    (todo : List (Nat × CTy × Sum CExpr (List UInt8)))
    {es' : ExprState} {ms' : Mem} {mods' : ModSet}
    (h : Sem.stepCompInit ty buf fs ms mods todo = some (es', ms', mods')) :
    ms' = ms ∧ mods' = mods ∧
    Sem.stepCompInit ty (buf.map (mapByte π)) (fs.map (mapExprFrame π)) mr (mapModSet π mods) todo =
      some (mapExprState π es', mr, mapModSet π mods) := by
  induction todo generalizing buf with
  | nil =>
    cases h; exact ⟨rfl, rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨off, fty, item⟩
    cases item with
    | inl e =>
      cases h; exact ⟨rfl, rfl, rfl⟩
    | inr bs =>
      unfold Sem.stepCompInit at h ⊢
      rw [opt_bind_eq_some] at h; obtain ⟨buf1, hsp, h⟩ := h
      have hmb : (bs.map MemByte.byte).map (mapByte π) = bs.map MemByte.byte := by
        simp [List.map_map, Function.comp_def, mapByte]
      rw [← hmb, spliceBytes_mapByte, hsp, Option.map_some, opt_bind_some]
      exact ih buf1 h

theorem MemSim.stepExprPure {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    {prog : Prog} {cfg : PointerConfig} (hnoZero : cfg.allowAddZeroAny = false)
    (hsim : MemSim π hidden ms mr)
    {env : Env} {mods mods' : ModSet} {es es' : ExprState}
    (h : Sem.stepExprPure prog cfg env ms mods es = some (es', ms', mods')) :
    ∃ mr', Sem.stepExprPure prog cfg (mapEnv π env) mr (mapModSet π mods) (mapExprState π es) =
        some (mapExprState π es', mr', mapModSet π mods') ∧
      MemSim π hidden ms' mr' ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  cases es with
  | eval w e fs =>
    cases w with
    | lval =>
      cases e with
      | var x =>
        unfold Sem.stepExprPure at h ⊢
        simp only [mapExprState, lookup_mapEnv] at h ⊢
        cases hl : env.lookup x with
        | none => rw [hl] at h; cases h
        | some p =>
          rcases p with ⟨b, ty⟩; rw [hl] at h
          simp only [Option.map_some, Option.some.injEq] at h; cases h
          exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | index base idx =>
        cases h
        exact ⟨mr, by simp [Sem.stepExprPure, mapExprState, mapExprFrame, subscriptBound_mapEnv],
          hsim, fun _ _ => rfl, rfl⟩
      | _ =>
        unfold Sem.stepExprPure at h ⊢; dsimp only [mapExprState, mapExprFrame] at *
        cases h <;> exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
    | rval =>
      cases e with
      | var x =>
        unfold Sem.stepExprPure at h ⊢
        simp only [mapExprState, lookup_mapEnv] at h ⊢
        cases hl : env.lookup x with
        | none =>
          rw [hl] at h
          cases he : enumConst? prog.tags x with
          | some ev => rw [he] at h; simp only [Option.some.injEq] at h; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
          | none =>
            rw [he] at h
            cases hp : prog.fnProtos x with
            | none => rw [hp] at h; cases h
            | some sig => rw [hp] at h; simp only [Option.map_some, Option.some.injEq] at h; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
        | some p =>
          rcases p with ⟨b, ty⟩; rw [hl] at h
          simp only [Option.map_some, Option.map_eq_some_iff] at h ⊢
          obtain ⟨res, hr, hpair⟩ := h; cases hpair
          exact ⟨mr, ⟨mapExprRes π res, hsim.readPlace hr, rfl⟩, hsim, fun _ _ => rfl, rfl⟩
      | sizeOfExpr e1 =>
        unfold Sem.stepExprPure at h ⊢
        simp only [mapExprState, exprType?_mapEnv] at h ⊢
        cases ht : exprType? prog.tags env prog.fnProtos e1 with
        | none => rw [ht] at h; cases h
        | some ty => rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | offsetOf ty path =>
        unfold Sem.stepExprPure at h ⊢
        simp only [mapExprState] at h ⊢
        cases hm : memberPath? prog.tags ty path with
        | none => rw [hm] at h; cases h
        | some p => rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | vaStart ap =>
        unfold Sem.stepExprPure at h ⊢
        dsimp only [mapExprState] at *
        rw [opt_bind_eq_some] at h; obtain ⟨⟨b, ty⟩, hl, h⟩ := h
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hva, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨m1, hw, h⟩ := h
        cases h
        obtain ⟨mr', hwr', hsim', _, hhid, hnxt⟩ := hsim.writeBytes hw
        simp only [List.map_replicate, mapByte] at hwr'
        refine ⟨mr', ?_, hsim', hhid, hnxt⟩
        rw [lookup_mapEnv, hl, Option.map_some, opt_bind_some, opt_guard_true hva, opt_bind_some,
          hwr', opt_bind_some]; rfl
      | vaEnd ap =>
        unfold Sem.stepExprPure at h ⊢
        dsimp only [mapExprState] at *
        rw [opt_bind_eq_some] at h; obtain ⟨⟨b, ty⟩, hl, h⟩ := h
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hva, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨m1, hw, h⟩ := h
        cases h
        obtain ⟨mr', hwr', hsim', _, hhid, hnxt⟩ := hsim.writeBytes hw
        simp only [List.map_replicate, mapByte] at hwr'
        refine ⟨mr', ?_, hsim', hhid, hnxt⟩
        rw [lookup_mapEnv, hl, Option.map_some, opt_bind_some, opt_guard_true hva, opt_bind_some,
          hwr', opt_bind_some]; rfl
      | compoundLit ty iv =>
        unfold Sem.stepExprPure at h ⊢
        simp only [mapExprState] at h ⊢
        cases hu : ty.unqual with
        | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | array _ _ =>
          simp only [hu] at h ⊢
          rw [opt_bind_eq_some] at h; obtain ⟨todo, hfl, hsc⟩ := h
          obtain ⟨rfl, rfl, hsc'⟩ := stepCompInit_map π ty _ fs ms mr mods todo hsc
          have hrep : (List.replicate (sizeofTy prog.tags ty) (MemByte.byte 0)).map (mapByte π) =
              List.replicate (sizeofTy prog.tags ty) (MemByte.byte 0) := by
            simp [List.map_replicate, mapByte]
          rw [hrep] at hsc'
          rw [hfl, opt_bind_some]
          exact ⟨mr, hsc', hsim, fun _ _ => rfl, rfl⟩
        | _ =>
          simp only [hu] at h ⊢
          cases iv with
          | expr e => cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
          | list xs =>
            cases xs with
            | nil => cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
            | cons x xs' =>
              cases x <;> cases xs' <;> (try cases h) <;> exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
          | _ => cases h
      | index base idx =>
        cases h
        exact ⟨mr, by simp [Sem.stepExprPure, mapExprState, mapExprFrame, subscriptBound_mapEnv],
          hsim, fun _ _ => rfl, rfl⟩
      | _ =>
        unfold Sem.stepExprPure at h ⊢; dsimp only [mapExprState, mapExprFrame] at *
        cases h <;> exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
  | ret rv fs =>
    cases fs with
    | nil => cases rv <;> unfold Sem.stepExprPure at h <;> cases h
    | cons f rest =>
      cases f with
      | unaryF op =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, Option.map_eq_some_iff] at h ⊢
        obtain ⟨⟨rv', rt'⟩, he, hpair⟩ := h; cases hpair
        rw [evalUnary_mapVal, he]; exact ⟨mr, by simp, hsim, fun _ _ => rfl, rfl⟩
      | binLhsF op r =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> (cases h <;> exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
      | binRhsF op v1 t1 =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, Option.map_eq_some_iff] at h ⊢
        obtain ⟨⟨rv', rt'⟩, hb, hpair⟩ := h; cases hpair
        exact ⟨mr, ⟨(mapVal π rv', rt'), hsim.applyBinary hb, rfl⟩, hsim, fun _ _ => rfl, rfl⟩
      | logAndF r =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases b <;> (cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
      | logAndEndF =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | logOrF r =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases b <;> (cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
      | logOrEndF =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | condF t f_ =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | commaF r =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> (cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
      | castF ty =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, Option.map_eq_some_iff] at h ⊢
        obtain ⟨cv, hc, hpair⟩ := h; cases hpair
        exact ⟨mr, ⟨mapVal π cv, hsim.castVal hc, rfl⟩, hsim, fun _ _ => rfl, rfl⟩
      | derefF w =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        rename_i p pty
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons] at h ⊢
        cases hu : pty.unqual with
        | ptr el =>
          simp only [hu] at h ⊢
          cases p with
          | ptr pb poff =>
            simp only [mapVal] at h ⊢
            rw [opt_bind_eq_some] at h; obtain ⟨res, hr, h⟩ := h
            cases h
            exact ⟨mr, by rw [hsim.readSelection hr, opt_bind_some]; rfl, hsim, fun _ _ => rfl, rfl⟩
          | _ => simp at h
        | fnPtr rt ps va =>
          simp only [hu] at h ⊢
          cases w with
          | lval => simp at h
          | rval =>
            cases p with
            | fnPtr s => cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
            | _ => simp at h
        | _ => simp [hu] at h
      | addrOfF =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> (cases h <;> exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
      | indexBaseF w idx bound =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> (cases h <;> exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
      | indexIdxF w p pty bound =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons, valAsInt?_mapVal] at h ⊢
        cases hu : pty.unqual with
        | ptr el =>
          simp only [hu] at h ⊢
          rw [opt_bind_eq_some] at h; obtain ⟨⟨ik, iv⟩, hv, h⟩ := h
          rw [opt_bind_eq_some] at h; obtain ⟨pv, ha, h⟩ := h
          cases pv with
          | ptr b o origin =>
            rw [opt_bind_eq_some] at h; obtain ⟨res, hr, h⟩ := h
            cases h
            refine ⟨mr, ?_, hsim, fun _ _ => rfl, rfl⟩
            have ha' := hsim.evalSubscript ha
            rw [show mapVal π (Val.ptr b o origin) = Val.ptr (π b) o origin from rfl] at ha'
            rw [hv, opt_bind_some]; dsimp only
            rw [subscriptAddress_map, ha', opt_bind_some]; dsimp only
            rw [hsim.readSelection hr, opt_bind_some]; rfl
          | _ => simp at h
        | _ => simp [hu] at h
      | memberF w fld =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨⟨foff, fty⟩, hfl, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨res, hr, h⟩ := h
        cases h
        refine ⟨mr, ?_, hsim, fun _ _ => rfl, rfl⟩
        rw [hfl, opt_bind_some, hsim.readSelection hr, opt_bind_some]; rfl
      | arrowF w fld =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        rename_i p pty
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons] at h ⊢
        cases hu : pty.unqual with
        | ptr sty =>
          simp only [hu] at h ⊢
          cases p with
          | ptr pb poff =>
            simp only [mapVal] at h ⊢
            rw [opt_guard_bind_eq_some] at h; obtain ⟨hcover, h⟩ := h
            rw [opt_guard_true hcover, opt_bind_some]
            rw [opt_bind_eq_some] at h; obtain ⟨⟨foff, fty⟩, hfl, h⟩ := h
            rw [opt_bind_eq_some] at h; obtain ⟨res, hr, h⟩ := h
            cases h
            refine ⟨mr, ?_, hsim, fun _ _ => rfl, rfl⟩
            rw [hfl, opt_bind_some, hsim.readSelection hr, opt_bind_some]; rfl
          | _ => simp at h
        | _ => simp [hu] at h
      | assignLhsF op rhs =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> (cases h <;> exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
      | assignRhsF op b off lty =>
        unfold Sem.stepExprPure at h ⊢
        simp only [mapExprState, mapExprFrame, List.map_cons] at h ⊢
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hc, h⟩ := h
        rw [conflicts_mapModSet, opt_guard_true hc, opt_bind_some]
        cases hop : assignOpToBin? op with
        | none =>
          simp only [hop] at h ⊢
          rw [opt_bind_eq_some] at h; obtain ⟨⟨res, m1⟩, hw, h⟩ := h
          cases h
          obtain ⟨mr', hwr', hsim', _, hhid, hnxt⟩ := hsim.writePlace hw
          exact ⟨mr', by rw [hwr', opt_bind_some]; rfl, hsim', hhid, hnxt⟩
        | some bop =>
          simp only [hop] at h ⊢
          cases hrd : Sem.readVal prog.tags ms b off lty with
          | none =>
            rw [hrd, hnoZero] at h; simp at h
          | some oldV =>
            rw [hrd] at h; dsimp only at h
            rw [hsim.readVal hrd]; dsimp only
            cases rv with
            | rval rval rty =>
              simp only [mapExprRes] at h ⊢
              rw [opt_bind_eq_some] at h; obtain ⟨⟨nv, nt⟩, hab, h⟩ := h
              dsimp only at h
              rw [opt_bind_eq_some] at h; obtain ⟨⟨res, m1⟩, hw, h⟩ := h
              cases h
              obtain ⟨mr', hwr', hsim', _, hhid, hnxt⟩ := hsim.writePlace hw
              rw [show mapExprRes π (.rval nv lty) = .rval (mapVal π nv) lty from rfl] at hwr'
              refine ⟨mr', ?_, hsim', hhid, hnxt⟩
              rw [hsim.applyBinary hab, opt_bind_some]; dsimp only
              rw [hwr', opt_bind_some]; rfl
            | _ => simp at h
      | incDecF op =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        rename_i b off lty origin
        simp only [mapExprState, mapExprRes, mapExprFrame, List.map_cons] at h ⊢
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hc, h⟩ := h
        rw [conflicts_mapModSet, opt_guard_true hc, opt_bind_some]
        rw [opt_bind_eq_some] at h; obtain ⟨oldV, hrd, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨⟨nv, nt⟩, hab, h⟩ := h
        dsimp only at h
        rw [opt_bind_eq_some] at h; obtain ⟨m1, hw, h⟩ := h
        cases h
        obtain ⟨mr', hwr', hsim', _, hhid, hnxt⟩ := hsim.writeVal hw
        have hab' := hsim.applyBinary hab
        cases op <;> (
          change Sem.applyBinary cfg prog.tags mr .add (mapVal π oldV) lty
            (Val.int .i32 _) (.int .i32) = some (mapVal π nv, nt) at hab'
          refine ⟨mr', ?_, hsim', hhid, hnxt⟩
          rw [hsim.readVal hrd, opt_bind_some, hab', opt_bind_some]; dsimp only
          rw [hwr', opt_bind_some]; rfl)
      | callFnF args =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        rename_i v ty
        cases v <;> cases args <;> try (cases h; done)
        cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | callArgF sym fnTy done todo =>
        cases rv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        cases todo with
        | nil => cases h
        | cons arg tl =>
          cases h; exact ⟨mr, by simp [mapExprState, mapExprFrame, mapExprRes], hsim, fun _ _ => rfl, rfl⟩
      | compInitF ty buf off fty rest =>
        unfold Sem.stepExprPure at h ⊢
        simp only [mapExprState, mapExprFrame, List.map_cons] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨buf', he, hsc⟩ := h
        obtain ⟨rfl, rfl, hsc'⟩ := stepCompInit_map π ty buf' _ ms mr mods rest hsc
        rw [hsim.encodeResBytes he, opt_bind_some]
        exact ⟨mr, hsc', hsim, fun _ _ => rfl, rfl⟩

/-! ### Continuation Unwinding Equivariance -/

theorem findInStmt_ifStmt (lbl : String) (env : Env) (blks : List BlockId)
    (c : CExpr) (t : CStmt) (f? : Option CStmt) (k : Cont) :
    findInStmt lbl env blks (.ifStmt c t f?) k =
      match findInStmt lbl env blks t k with
      | some res => some res
      | none => match f? with | some f => findInStmt lbl env blks f k | none => none := by
  cases f? <;> delta findInStmt <;> rfl

mutual
theorem findInStmts_map (π : BlockPerm) (lbl : String) (env : Env) (blks : List BlockId)
    (k : Cont) : ∀ ss : List CStmt,
    findInStmts lbl (mapEnv π env) (blks.map π) (mapCont π k) ss =
      (findInStmts lbl env blks k ss).map fun (s', e', b', k') =>
        (s', mapEnv π e', b'.map π, mapCont π k')
  | [] => rfl
  | hd :: tl => by
    have hk' : (if tl.isEmpty then mapCont π k else Cont.stmts tl (mapCont π k)) =
        mapCont π (if tl.isEmpty then k else Cont.stmts tl k) := by
      cases tl <;> rfl
    change (match findInStmt lbl (mapEnv π env) (blks.map π) hd
        (if tl.isEmpty then mapCont π k else Cont.stmts tl (mapCont π k)) with
      | some res => some res
      | none => findInStmts lbl (mapEnv π env) (blks.map π) (mapCont π k) tl) =
      (match findInStmt lbl env blks hd (if tl.isEmpty then k else Cont.stmts tl k) with
      | some res => some res
      | none => findInStmts lbl env blks k tl).map _
    rw [hk', findInStmt_map π lbl env blks (if tl.isEmpty then k else Cont.stmts tl k) hd]
    cases findInStmt lbl env blks hd (if tl.isEmpty then k else Cont.stmts tl k) with
    | some res => rfl
    | none => exact findInStmts_map π lbl env blks k tl

theorem findInStmt_map (π : BlockPerm) (lbl : String) (env : Env) (blks : List BlockId)
    (k : Cont) : ∀ s : CStmt,
    findInStmt lbl (mapEnv π env) (blks.map π) s (mapCont π k) =
      (findInStmt lbl env blks s k).map fun (s', e', b', k') =>
        (s', mapEnv π e', b'.map π, mapCont π k')
  | .labelStmt l body => by
    change (if l == lbl then some (body, mapEnv π env, blks.map π, mapCont π k)
            else findInStmt lbl (mapEnv π env) (blks.map π) body (mapCont π k)) =
           (if l == lbl then some (body, env, blks, k)
            else findInStmt lbl env blks body k).map _
    by_cases h : (l == lbl) = true
    · simp [h]
    · simp only [h]; exact findInStmt_map π lbl env blks k body
  | .block ss => by
    change findInStmts lbl (mapEnv π env) [] (.blockEnd (mapEnv π env) (blks.map π) (mapCont π k)) ss =
      (findInStmts lbl env [] (.blockEnd env blks k) ss).map _
    exact findInStmts_map π lbl env [] (.blockEnd env blks k) ss
  | .ifStmt _ t f? => by
    rw [findInStmt_ifStmt, findInStmt_ifStmt, findInStmt_map π lbl env blks k t]
    cases findInStmt lbl env blks t k with
    | some _ => rfl
    | none =>
      cases f? with
      | none => rfl
      | some f => exact findInStmt_map π lbl env blks k f
  | .whileStmt c body => by
    change findInStmt lbl (mapEnv π env) (blks.map π) body (.loop (some c) none body false (mapCont π k)) =
      (findInStmt lbl env blks body (.loop (some c) none body false k)).map _
    exact findInStmt_map π lbl env blks (.loop (some c) none body false k) body
  | .doWhileStmt body c => by
    change findInStmt lbl (mapEnv π env) (blks.map π) body (.loop (some c) none body true (mapCont π k)) =
      (findInStmt lbl env blks body (.loop (some c) none body true k)).map _
    exact findInStmt_map π lbl env blks (.loop (some c) none body true k) body
  | .forStmt _ c? stp? body => by
    change findInStmt lbl (mapEnv π env) (blks.map π) body (.loop c? stp? body false (mapCont π k)) =
      (findInStmt lbl env blks body (.loop c? stp? body false k)).map _
    exact findInStmt_map π lbl env blks (.loop c? stp? body false k) body
  | .switchStmt _ body => by
    change findInStmt lbl (mapEnv π env) (blks.map π) body (.switchCont (mapCont π k)) =
      (findInStmt lbl env blks body (.switchCont k)).map _
    exact findInStmt_map π lbl env blks (.switchCont k) body
  | .caseStmt _ body => by
    change findInStmt lbl (mapEnv π env) (blks.map π) body (mapCont π k) =
      (findInStmt lbl env blks body k).map _
    exact findInStmt_map π lbl env blks k body
  | .defaultStmt body => by
    change findInStmt lbl (mapEnv π env) (blks.map π) body (mapCont π k) =
      (findInStmt lbl env blks body k).map _
    exact findInStmt_map π lbl env blks k body
  | .nop | .expr _ | .decl _ | .decls _ | .breakStmt | .continueStmt
  | .returnStmt _ | .gotoStmt _ | .fallthrough | .asmStmt .. => rfl
end

def ContBlksVis (hidden : BlockId → Prop) (π : BlockPerm) : Cont → Prop
  | .stop _ => True
  | .stmts _ k | .loop _ _ _ _ k | .switchCont k => ContBlksVis hidden π k
  | .blockEnd _ blks k => (∀ b ∈ blks, ¬ hidden (π b)) ∧ ContBlksVis hidden π k
  | .callFrame _ rb _ _ _ _ k => (∀ b ∈ rb, ¬ hidden (π b)) ∧ ContBlksVis hidden π k

theorem topRetTy_mapCont (π : BlockPerm) (k : Cont) :
    (mapCont π k).topRetTy = k.topRetTy := by
  induction k <;> simp [mapCont, Cont.topRetTy, *]

theorem MemSim.unwindBreak {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    (hsim : MemSim π hidden ms mr)
    (hblks : ∀ b ∈ blks, ¬ hidden (π b)) (hk : ContBlksVis hidden π k)
    (h : Sem.unwindBreak ms env blks k = some (env', blks', ms', k')) :
    ∃ mr', Sem.unwindBreak mr (mapEnv π env) (blks.map π) (mapCont π k) =
        some (mapEnv π env', blks'.map π, mr', mapCont π k') ∧
      MemSim π hidden ms' mr' ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  induction k generalizing ms mr env blks with
  | stmts _ rest ih =>
    exact ih hsim hblks hk h
  | blockEnd se sb rest ih =>
    obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
    obtain ⟨mr', hu, hsim', hhid2, hnxt⟩ := ih hsim1 hk.1 hk.2 h
    exact ⟨mr', hu, hsim', fun r hr => (hhid2 r hr).trans (hhid1 r hr), hnxt⟩
  | loop _ _ _ _ rest => cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
  | switchCont rest => cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
  | stop _ => cases h
  | callFrame _ _ _ _ _ _ _ => cases h

theorem MemSim.unwindContinue {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    (hsim : MemSim π hidden ms mr)
    (hblks : ∀ b ∈ blks, ¬ hidden (π b)) (hk : ContBlksVis hidden π k)
    (h : Sem.unwindContinue ms env blks k = some (c?, stp?, body, isDo, env', blks', ms', k')) :
    ∃ mr', Sem.unwindContinue mr (mapEnv π env) (blks.map π) (mapCont π k) =
        some (c?, stp?, body, isDo, mapEnv π env', blks'.map π, mr', mapCont π k') ∧
      MemSim π hidden ms' mr' ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  induction k generalizing ms mr env blks with
  | stmts _ rest ih => exact ih hsim hblks hk h
  | switchCont rest ih => exact ih hsim hblks hk h
  | blockEnd se sb rest ih =>
    obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
    obtain ⟨mr', hu, hsim', hhid2, hnxt⟩ := ih hsim1 hk.1 hk.2 h
    exact ⟨mr', hu, hsim', fun r hr => (hhid2 r hr).trans (hhid1 r hr), hnxt⟩
  | loop _ _ _ _ rest => cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
  | stop _ => cases h
  | callFrame _ _ _ _ _ _ _ => cases h

theorem MemSim.gotoInCont {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    {lbl : String} {env env' : Env} {blks blks' : List BlockId} {k k' : Cont} {s' : CStmt}
    (hsim : MemSim π hidden ms mr)
    (hblks : ∀ b ∈ blks, ¬ hidden (π b)) (hk : ContBlksVis hidden π k)
    (h : Sem.gotoInCont lbl ms env blks k = some (s', env', blks', ms', k')) :
    ∃ mr', Sem.gotoInCont lbl mr (mapEnv π env) (blks.map π) (mapCont π k) =
        some (s', mapEnv π env', blks'.map π, mr', mapCont π k') ∧
      MemSim π hidden ms' mr' ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  induction k generalizing ms mr env blks with
  | stop _ => cases h
  | stmts ss rest ih =>
    dsimp only [Sem.gotoInCont, mapCont] at h ⊢
    rw [findInStmts_map]
    cases hf : findInStmts lbl env blks rest ss with
    | some res => rw [hf, Option.some.injEq] at h; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
    | none => rw [hf] at h; exact ih hsim hblks hk h
  | blockEnd se sb rest ih =>
    obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
    obtain ⟨mr', hg, hsim', hhid2, hnxt⟩ := ih hsim1 hk.1 hk.2 h
    exact ⟨mr', hg, hsim', fun r hr => (hhid2 r hr).trans (hhid1 r hr), hnxt⟩
  | loop c? stp? body isDo rest ih =>
    dsimp only [Sem.gotoInCont, mapCont] at h ⊢
    have h1 := findInStmt_map π lbl env blks (.loop c? stp? body isDo rest) body
    simp only [mapCont] at h1; rw [h1]
    cases hf : findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some res => rw [hf, Option.some.injEq] at h; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
    | none => rw [hf] at h; exact ih hsim hblks hk h
  | switchCont rest ih => exact ih hsim hblks hk h
  | callFrame re rb rt fnBody fs ctx rest =>
    dsimp only [Sem.gotoInCont, mapCont] at h ⊢
    have h1 := findInStmt_map π lbl env blks (.callFrame re rb rt fnBody fs ctx rest) fnBody
    simp only [mapCont] at h1; rw [h1]
    cases hf : findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | some res => rw [hf, Option.some.injEq] at h; cases h; exact ⟨mr, rfl, hsim, fun _ _ => rfl, rfl⟩
    | none => rw [hf] at h; cases h

theorem MemSim.unwindReturn_none {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    {blks : List BlockId} {k : Cont}
    (hsim : MemSim π hidden ms mr)
    (hblks : ∀ b ∈ blks, ¬ hidden (π b)) (hk : ContBlksVis hidden π k)
    (h : Sem.unwindReturn ms blks k = none) :
    Sem.unwindReturn mr (blks.map π) (mapCont π k) = none := by
  induction k generalizing ms mr blks with
  | stop _ => rfl
  | stmts _ rest ih => exact ih hsim hblks hk h
  | loop _ _ _ _ rest ih => exact ih hsim hblks hk h
  | switchCont rest ih => exact ih hsim hblks hk h
  | blockEnd _ sb rest ih =>
    obtain ⟨hsim1, _⟩ := hsim.freeStack hblks
    exact ih hsim1 hk.1 hk.2 h
  | callFrame _ _ _ _ _ _ _ => cases h

theorem MemSim.unwindReturn_some {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    {blks rb : List BlockId} {k rk : Cont} {re : Env} {rt : CTy} {fs : List ExprFrame} {ctx : ExprCtx}
    (hsim : MemSim π hidden ms mr)
    (hblks : ∀ b ∈ blks, ¬ hidden (π b)) (hk : ContBlksVis hidden π k)
    (h : Sem.unwindReturn ms blks k = some (re, rb, rt, ms', fs, ctx, rk)) :
    ∃ mr', Sem.unwindReturn mr (blks.map π) (mapCont π k) =
        some (mapEnv π re, rb.map π, rt, mr', fs.map (mapExprFrame π), ctx, mapCont π rk) ∧
      MemSim π hidden ms' mr' ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  induction k generalizing ms mr blks with
  | stop _ => cases h
  | stmts _ rest ih => exact ih hsim hblks hk h
  | loop _ _ _ _ rest ih => exact ih hsim hblks hk h
  | switchCont rest ih => exact ih hsim hblks hk h
  | blockEnd _ sb rest ih =>
    obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
    obtain ⟨mr', hu, hsim', hhid2, hnxt⟩ := ih hsim1 hk.1 hk.2 h
    exact ⟨mr', hu, hsim', fun r hr => (hhid2 r hr).trans (hhid1 r hr), hnxt⟩
  | callFrame _ _ _ _ _ _ _ =>
    cases h
    obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
    exact ⟨mr.freeStack (blks.map π), rfl, hsim1, hhid1, rfl⟩

/-! ## 6. `stepDet` Forward Equivariance -/

/-- Relation pairing a shadow `RunState` with a real `RunState` having the same control/env/blks/k
renamed by `π` and memories related by `MemSim π hidden`. -/
inductive RunStateSim (π : BlockPerm) (hidden : BlockId → Prop) : RunState → RunState → Prop where
  | running {ctrl env blks ms mr os_s os_r k}
      (hsim : MemSim π hidden ms mr)
      (hblks : ∀ b ∈ blks, ¬ hidden (π b)) (hk : ContBlksVis hidden π k) :
      RunStateSim π hidden
        (.running ctrl env blks ms os_s k)
        (.running (mapControl π ctrl) (mapEnv π env) (blks.map π) mr os_r (mapCont π k))
  | returned {v ms mr os_s os_r}
      (hsim : MemSim π hidden ms mr) :
      RunStateSim π hidden (.returned v ms os_s) (.returned (mapVal π v) mr os_r)

theorem stepDet_ret_cons_eq (prog : Prog) (cfg : PointerConfig)
    (rv : ExprRes) (f : ExprFrame) (rest : List ExprFrame) (ctx : ExprCtx) (mods : ModSet)
    (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont)
    (h1 : f ≠ .callFnF []) (h2 : ∀ s t d, f ≠ .callArgF s t d []) (h3 : f ≠ .derefF .rval) :
    stepDet prog cfg (.running (.expr (.ret rv (f :: rest)) ctx mods) env blks m os k) =
      (stepExprPure prog cfg env m mods (.ret rv (f :: rest))).map fun (es', m', mods') =>
        .next (.running (.expr es' ctx mods') env blks m' os k) := by
  cases rv with
  | lval _ _ _ | structVal _ _ =>
    cases f with
    | callFnF args => cases args <;> rfl
    | callArgF _ _ _ todo => cases todo <;> rfl
    | derefF w => cases w <;> rfl
    | _ => rfl
  | rval v _ =>
    cases v with
    | fnPtr _ =>
      cases f with
      | callFnF args => cases args with | nil => exact absurd rfl h1 | cons _ _ => rfl
      | callArgF s t d todo => cases todo with | nil => exact absurd rfl (h2 s t d) | cons _ _ => rfl
      | derefF w => cases w <;> rfl
      | _ => rfl
    | ptr _ _ =>
      cases f with
      | callFnF args => cases args <;> rfl
      | callArgF s t d todo => cases todo with | nil => exact absurd rfl (h2 s t d) | cons _ _ => rfl
      | derefF w => cases w with | rval => exact absurd rfl h3 | lval => rfl
      | _ => rfl
    | _ =>
      cases f with
      | callFnF args => cases args <;> rfl
      | callArgF s t d todo => cases todo with | nil => exact absurd rfl (h2 s t d) | cons _ _ => rfl
      | derefF w => cases w <;> rfl
      | _ => rfl

/-- Postcondition of `stepDet_sim`, separated into a named definition so case splits on `hd`
never create dependent match couplings. -/
def StepDetSimPost (prog : Prog) (cfg : PointerConfig)
    (π : BlockPerm) (hidden : BlockId → Prop)
    (ctrl : Control) (env : Env) (blks : List BlockId) (ms mr : Mem)
    (os_s os_r : OSState) (k : Cont) : DetStep → Prop
  | .next ss' =>
      match ss' with
      | .running ctrl' env' blks' ms' os_s' k' =>
          os_s' = os_s ∧
          ∃ mr', stepDet prog cfg
              (.running (mapControl π ctrl) (mapEnv π env) (blks.map π) mr os_r (mapCont π k)) =
              some (.next (.running (mapControl π ctrl') (mapEnv π env') (blks'.map π) mr' os_r (mapCont π k'))) ∧
            MemSim π hidden ms' mr' ∧
            (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
            mr'.nextBlock = mr.nextBlock
      | .returned v ms' os_s' =>
          os_s' = os_s ∧
          ∃ mr', stepDet prog cfg
              (.running (mapControl π ctrl) (mapEnv π env) (blks.map π) mr os_r (mapCont π k)) =
              some (.next (.returned (mapVal π v) mr' os_r)) ∧
            MemSim π hidden ms' mr' ∧
            (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
            mr'.nextBlock = mr.nextBlock
      | .ub => False
  | .allocStr str fs ctx mods env' blks' ms' os_s' k' =>
      env' = env ∧ blks' = blks ∧ ms' = ms ∧ os_s' = os_s ∧ k' = k ∧
      stepDet prog cfg
        (.running (mapControl π ctrl) (mapEnv π env) (blks.map π) mr os_r (mapCont π k)) =
        some (.allocStr str (fs.map (mapExprFrame π)) ctx (mapModSet π mods)
          (mapEnv π env) (blks.map π) mr os_r (mapCont π k))
  | .allocLocal d init? rest env' blks' ms' os_s' k' =>
      env' = env ∧ blks' = blks ∧ ms' = ms ∧ os_s' = os_s ∧ k' = k ∧
      stepDet prog cfg
        (.running (mapControl π ctrl) (mapEnv π env) (blks.map π) mr os_r (mapCont π k)) =
        some (.allocLocal d (init?.map (mapExprRes π)) rest
          (mapEnv π env) (blks.map π) mr os_r (mapCont π k))
  | .callFn sym fnTy argVals fs ctx env' blks' ms' os_s' k' =>
      env' = env ∧ blks' = blks ∧ ms' = ms ∧ os_s' = os_s ∧ k' = k ∧
      stepDet prog cfg
        (.running (mapControl π ctrl) (mapEnv π env) (blks.map π) mr os_r (mapCont π k)) =
        some (.callFn sym fnTy (argVals.map fun (v, ty) => (mapVal π v, ty))
          (fs.map (mapExprFrame π)) ctx (mapEnv π env) (blks.map π) mr os_r (mapCont π k))
  | .readUndefInt .. => False

/-- Every deterministic `stepDet` on a shadow state `ss` (under `allowAddZeroAny = false`,
`allowUndefUIntRead = false`) lifts to the matching `stepDet` on the real state `sr`, preserving
all `hidden` blocks and `mr.nextBlock`. -/
theorem stepDet_sim {prog : Prog} {cfg : PointerConfig}
    (hnoZero : cfg.allowAddZeroAny = false) (hnoUndef : cfg.allowUndefUIntRead = false)
    {π : BlockPerm} {hidden : BlockId → Prop}
    {ctrl : Control} {env : Env} {blks : List BlockId} {ms mr : Mem} {os_s os_r : OSState} {k : Cont}
    (hsim : MemSim π hidden ms mr)
    (hblks : ∀ b ∈ blks, ¬ hidden (π b)) (hk : ContBlksVis hidden π k)
    {ds : DetStep}
    (hd : stepDet prog cfg (.running ctrl env blks ms os_s k) = some ds) :
    StepDetSimPost prog cfg π hidden ctrl env blks ms mr os_s os_r k ds := by
  cases ctrl with
  | expr es ctx mods =>
    cases es with
    | eval w e fs =>
      cases w with
      | lval =>
        unfold stepDet at hd
        simp only [Option.map_eq_some_iff] at hd
        obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
        obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
        refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
        unfold stepDet; simp only [mapControl, mapExprState, Option.map_eq_some_iff]
        exact ⟨_, hpr, rfl⟩
      | rval =>
        cases e with
        | strLit str =>
          cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | _ =>
          unfold stepDet at hd
          simp only [Option.map_eq_some_iff] at hd
          obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
          obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
          refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
          unfold stepDet; simp only [mapControl, mapExprState, Option.map_eq_some_iff]
          exact ⟨_, hpr, rfl⟩
    | ret rv fs =>
      cases fs with
      | nil =>
        cases ctx with
        | discard =>
          cases rv with
          | rval v _ => cases v <;> (cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
          | lval _ _ _ | structVal _ _ => cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
        | varInit d rest =>
          cases rv with
          | rval v _ => cases v <;> (cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
          | lval _ _ _ | structVal _ _ => cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | returnVal =>
          cases rv with
          | lval _ _ _ => unfold stepDet at hd; simp at hd
          | structVal bs _ =>
            unfold stepDet at hd
            cases hsu : k.topRetTy.unqual with
            | structTy _ | unionTy _ | anonStruct _ | anonUnion _ =>
              simp only [hsu] at hd
              by_cases hlen : (bs.length == sizeofTy prog.tags k.topRetTy) = true
              · simp only [hlen, ↓reduceIte, Option.some.injEq] at hd; subst hd
                cases hu : Sem.unwindReturn ms blks k with
                | none =>
                  have hun := hsim.unwindReturn_none hblks hk hu
                  obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
                  refine ⟨rfl, mr.freeStack (blks.map π), ?_, hsim1, hhid1, rfl⟩
                  unfold stepDet
                  simp [mapControl, mapExprState, mapExprRes, mapVal, topRetTy_mapCont, hsu, hlen, hun]
                | some res =>
                  rcases res with ⟨re, rb, rt, ms', fs', rctx, rk⟩
                  obtain ⟨mr', hur, hsim', hhid', hnxt'⟩ := hsim.unwindReturn_some hblks hk hu
                  refine ⟨rfl, mr', ?_, hsim', hhid', hnxt'⟩
                  unfold stepDet
                  simp [mapControl, mapExprState, mapExprRes, mapModSet, topRetTy_mapCont, hsu, hlen, hur]
              · simp [hlen] at hd
            | _ => simp [hsu] at hd
          | rval v ty =>
            unfold stepDet at hd
            by_cases hvd : k.topRetTy.isVoid = true
            · simp only [hvd, ↓reduceIte, Option.some.injEq] at hd
              subst hd
              cases hu : Sem.unwindReturn ms blks k with
              | none =>
                have hun := hsim.unwindReturn_none hblks hk hu
                obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
                refine ⟨rfl, mr.freeStack (blks.map π), ?_, hsim1, hhid1, rfl⟩
                unfold stepDet; simp [mapControl, mapExprState, mapExprRes, mapVal, topRetTy_mapCont, hvd, hun]
              | some res =>
                rcases res with ⟨re, rb, rt, ms', fs', rctx, rk⟩
                obtain ⟨mr', hur, hsim', hhid', hnxt'⟩ := hsim.unwindReturn_some hblks hk hu
                refine ⟨rfl, mr', ?_, hsim', hhid', hnxt'⟩
                unfold stepDet; simp [mapControl, mapExprState, mapExprRes, mapVal, mapModSet, topRetTy_mapCont, hvd, hur]
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd
              obtain ⟨cv, hc, rfl⟩ := hd
              have hcr := hsim.castVal hc
              cases hu : Sem.unwindReturn ms blks k with
              | none =>
                have hun := hsim.unwindReturn_none hblks hk hu
                obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
                refine ⟨rfl, mr.freeStack (blks.map π), ?_, hsim1, hhid1, rfl⟩
                unfold stepDet; simp [mapControl, mapExprState, mapExprRes, topRetTy_mapCont, hvd, hcr, hun]
              | some res =>
                rcases res with ⟨re, rb, rt, ms', fs', rctx, rk⟩
                obtain ⟨mr', hur, hsim', hhid', hnxt'⟩ := hsim.unwindReturn_some hblks hk hu
                refine ⟨rfl, mr', ?_, hsim', hhid', hnxt'⟩
                unfold stepDet; simp [mapControl, mapExprState, mapExprRes, mapModSet, topRetTy_mapCont, hvd, hcr, hur]
        | branch t f =>
          cases rv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨b, hb, rfl⟩ := hd
          refine ⟨rfl, mr, ?_, hsim, fun _ _ => rfl, rfl⟩
          unfold stepDet; simp [mapControl, mapExprState, mapExprRes, isTruthy_mapVal, hb]
        | whileCond c body =>
          cases rv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨b, hb, rfl⟩ := hd
          cases b <;> (refine ⟨rfl, mr, ?_, hsim, fun _ _ => rfl, rfl⟩; unfold stepDet; simp [mapControl, mapExprState, mapExprRes, mapCont, isTruthy_mapVal, hb])
        | doWhileCond body c =>
          cases rv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨b, hb, rfl⟩ := hd
          cases b <;> (refine ⟨rfl, mr, ?_, hsim, fun _ _ => rfl, rfl⟩; unfold stepDet; simp [mapControl, mapExprState, mapExprRes, mapCont, isTruthy_mapVal, hb])
        | forCond c stp? body =>
          cases rv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨b, hb, rfl⟩ := hd
          cases b <;> (refine ⟨rfl, mr, ?_, hsim, fun _ _ => rfl, rfl⟩; unfold stepDet; simp [mapControl, mapExprState, mapExprRes, mapCont, isTruthy_mapVal, hb])
        | forStep c? stp? body =>
          cases rv with
          | rval v _ => cases v <;> (cases hd; cases c? <;> exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
          | lval _ _ _ | structVal _ _ => cases hd; cases c? <;> exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
        | switchScrut body =>
          cases rv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨⟨ik, iv⟩, hv, rfl⟩ := hd
          cases hsw : findSwitchTarget iv body <;> (
            refine ⟨rfl, mr, ?_, hsim, fun _ _ => rfl, rfl⟩
            unfold stepDet; simp [mapControl, mapExprState, mapExprRes, mapCont, valAsInt?_mapVal, hv, hsw])
      | cons f rest =>
        cases f with
        | callFnF args =>
          cases args with
          | nil =>
            cases rv with
            | rval v ty =>
              cases v with
              | fnPtr sym => cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              | _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
            | _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
          | cons a tl =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
            obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
            refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
            change stepDet prog cfg (.running (.expr (.ret (mapExprRes π rv) (.callFnF (a :: tl) :: rest.map (mapExprFrame π))) ctx (mapModSet π mods)) _ _ _ _ _) = _
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
        | callArgF sym fnTy done todo =>
          cases todo with
          | nil =>
            cases rv with
            | rval v ty =>
              cases v <;> (cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [mapControl, mapExprState, mapExprRes, mapExprFrame, mapVal]; rfl⟩)
            | _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
          | cons a tl =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
            obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
            refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
            change stepDet prog cfg (.running (.expr (.ret (mapExprRes π rv) (.callArgF sym fnTy _ (a :: tl) :: rest.map (mapExprFrame π))) ctx (mapModSet π mods)) _ _ _ _ _) = _
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
        | derefF w =>
          cases w with
          | lval =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
            obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
            refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
            change stepDet prog cfg (.running (.expr (.ret (mapExprRes π rv) (.derefF .lval :: rest.map (mapExprFrame π))) ctx (mapModSet π mods)) _ _ _ _ _) = _
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
          | rval =>
            cases rv with
            | rval v pty =>
              cases v with
              | ptr b off origin =>
                unfold stepDet at hd; dsimp only at hd
                cases hp : Sem.stepExprPure prog cfg env ms mods
                    (.ret (.rval (.ptr b off origin) pty) (.derefF .rval :: rest)) with
                | none =>
                  rw [hp] at hd; simp [undefUIntDeref?, hnoUndef] at hd
                | some pr =>
                  rcases pr with ⟨es', ms', mods'⟩
                  rw [hp, Option.some.injEq] at hd; subst hd
                  obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
                  simp only [mapExprState, mapExprRes, mapExprFrame, mapVal, List.map_cons] at hpr
                  refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
                  unfold stepDet; simp only [mapControl, mapExprState, mapExprRes, mapExprFrame, mapVal, List.map_cons, hpr]
              | _ =>
                unfold stepDet at hd
                simp only [Option.map_eq_some_iff] at hd
                obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
                obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
                refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
                unfold stepDet; simp only [mapControl, mapExprState, mapExprRes, mapExprFrame, mapVal, List.map_cons, Option.map_eq_some_iff]
                exact ⟨_, hpr, rfl⟩
            | _ =>
              unfold stepDet at hd
              simp only [Option.map_eq_some_iff] at hd
              obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
              obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
              refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
              unfold stepDet; simp only [mapControl, mapExprState, mapExprRes, mapExprFrame, List.map_cons, Option.map_eq_some_iff]
              exact ⟨_, hpr, rfl⟩
        | _ =>
          rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
          simp only [Option.map_eq_some_iff] at hd
          obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
          obtain ⟨mr', hpr, hsim', hhid, hnxt⟩ := hsim.stepExprPure hnoZero hp
          refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
          change stepDet prog cfg (.running (.expr (.ret (mapExprRes π rv) (mapExprFrame π _ :: rest.map (mapExprFrame π))) ctx (mapModSet π mods)) _ _ _ _ _) = _
          rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp [mapExprFrame]) (by simp [mapExprFrame]) (by simp [mapExprFrame])]
          exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
  | stmt st =>
    cases st with
    | nop =>
      cases k with
      | stmts ss rest => cases ss <;> (cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
      | switchCont rest => cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | blockEnd se sb rest =>
        cases hd
        obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
        exact ⟨rfl, mr.freeStack (blks.map π), rfl, hsim1, hhid1, rfl⟩
      | loop c? stp? body isDo rest =>
        cases hd
        cases isDo <;> cases stp? <;> cases c? <;> exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | stop rt =>
        cases hd
        obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
        have hmv : mapVal π (if rt.isVoid then .void else .undef) = if rt.isVoid then .void else .undef := by
          split <;> rfl
        exact ⟨rfl, mr.freeStack (blks.map π), by rw [hmv]; rfl, hsim1, hhid1, rfl⟩
      | callFrame re rb rt body fs ctx rest =>
        cases hd
        obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
        have hmv : mapVal π (if rt.isVoid then .void else .undef) = if rt.isVoid then .void else .undef := by
          split <;> rfl
        refine ⟨rfl, mr.freeStack (blks.map π), ?_, hsim1, hhid1, rfl⟩
        change some (DetStep.next (.running (.expr (.ret (.rval (if rt.isVoid then .void else .undef) rt)
          (fs.map (mapExprFrame π))) ctx []) (mapEnv π re) (rb.map π) (mr.freeStack (blks.map π)) os_r (mapCont π rest))) = _
        simp only [mapControl, mapExprState, mapExprRes, mapModSet, List.map_nil, hmv]
    | fallthrough | expr _ | decl _ | ifStmt _ _ _ | whileStmt _ _ | doWhileStmt _ _
    | switchStmt _ _ | caseStmt _ _ | defaultStmt _ | labelStmt _ _ =>
      cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
    | asmStmt _ _ _ _ => cases hd
    | decls ds =>
      cases ds with
      | nil => cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | cons d rest =>
        unfold stepDet at hd
        by_cases hst : d.isStatic = true
        · simp only [hst, ↓reduceIte, Option.some.injEq] at hd; subst hd
          refine ⟨rfl, mr, ?_, hsim, fun _ _ => rfl, rfl⟩
          unfold stepDet; simp [mapControl, hst]
        · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hd
          cases hi : d.init? with
          | none =>
            simp only [hi, Option.some.injEq] at hd; subst hd
            refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
            unfold stepDet; simp [mapControl, hst, hi]
          | some iv =>
            cases iv with
            | expr e =>
              simp only [hi, Option.some.injEq] at hd; subst hd
              refine ⟨rfl, mr, ?_, hsim, fun _ _ => rfl, rfl⟩
              unfold stepDet; simp [mapControl, mapExprState, mapModSet, hst, hi]
            | _ =>
              simp only [hi, Option.some.injEq] at hd; subst hd
              refine ⟨rfl, mr, ?_, hsim, fun _ _ => rfl, rfl⟩
              unfold stepDet; simp [mapControl, mapExprState, mapModSet, hst, hi]
    | block ss =>
      cases ss with
      | nil => cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | cons hdS tl =>
        cases hd; cases tl <;> exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
    | forStmt init? c? stp? body =>
      cases init? <;> cases c? <;> (cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩)
    | breakStmt =>
      unfold stepDet at hd
      simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨e', b', ms', k'⟩, hu, rfl⟩ := hd
      obtain ⟨mr', hur, hsim', hhid, hnxt⟩ := hsim.unwindBreak hblks hk hu
      refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
      unfold stepDet; simp [mapControl, hur]
    | continueStmt =>
      unfold stepDet at hd
      simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨c?, stp?, body, isDo, e', b', ms', k'⟩, hu, rfl⟩ := hd
      obtain ⟨mr', hur, hsim', hhid, hnxt⟩ := hsim.unwindContinue hblks hk hu
      cases isDo <;> cases stp? <;> cases c? <;> (
        refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
        unfold stepDet; simp [mapControl, hur]; rfl)
    | gotoStmt lbl =>
      unfold stepDet at hd
      simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨s', e', b', ms', k'⟩, hg, rfl⟩ := hd
      obtain ⟨mr', hgr, hsim', hhid, hnxt⟩ := hsim.gotoInCont hblks hk hg
      refine ⟨rfl, mr', ?_, hsim', hhid, hnxt⟩
      unfold stepDet; simp [mapControl, hgr]
    | returnStmt e? =>
      cases e? with
      | some e => cases hd; exact ⟨rfl, mr, rfl, hsim, fun _ _ => rfl, rfl⟩
      | none =>
        unfold stepDet at hd
        by_cases hvd : k.topRetTy.isVoid = true
        · simp only [hvd, ↓reduceIte, Option.some.injEq] at hd
          subst hd
          cases hu : Sem.unwindReturn ms blks k with
          | none =>
            have hun := hsim.unwindReturn_none hblks hk hu
            obtain ⟨hsim1, hhid1⟩ := hsim.freeStack hblks
            refine ⟨rfl, mr.freeStack (blks.map π), ?_, hsim1, hhid1, rfl⟩
            unfold stepDet; simp [mapControl, mapVal, topRetTy_mapCont, hvd, hun]
          | some res =>
            rcases res with ⟨re, rb, rt, ms', fs', rctx, rk⟩
            obtain ⟨mr', hur, hsim', hhid', hnxt'⟩ := hsim.unwindReturn_some hblks hk hu
            refine ⟨rfl, mr', ?_, hsim', hhid', hnxt'⟩
            unfold stepDet; simp [mapControl, mapExprState, mapExprRes, mapVal, mapModSet, topRetTy_mapCont, hvd, hur]
        · simp [hvd] at hd

end Libpsl.Proof.Psl
