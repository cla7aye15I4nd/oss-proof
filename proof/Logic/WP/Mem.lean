import Logic.WP.Field
import Logic.WP.Ext
import Logic.WP.Scope
import Logic.Interface.LibcAxioms
import Logic.Interface.Auto

/-!
# Globals, plain pointers, pointer arithmetic, and byte slices (`Logic.WP.Mem`)

* `lift` combinators (`ownFrag_empty_bupd`, `lift_emp_bupd`, `wpA_bupd`, `lift_pure_sep`,
  `lift_and_pure`, `lift_or`, `lift_exists`, `lift_byteSlice_split`, `lift_byteSlice_merge`,
  `lift_byteSlice_weaken`, `lift_validPtr_livePtr`, `lift_blockOwned_writable`,
  `lift_writable_readable`, `lift_readable_livePtr`, `lift_blockOwned_livePtr`).
* `Reads` block facts (`WritableAt`, `ReadableAt`, `reads_writable`, `reads_writable_of_owned`,
  `reads_readable`, `reads_readable_of_owned`, `reads_live_of_owned`, `reads_live_of_readable`,
  `reads_live_of_valid`).
* Compositional `evalA` rules for pointer casts (`evalA_cast`) and pointer arithmetic
  (`evalA_ptrAdd`, `evalA_ptrAdd_byte`).
* Global variable accesses: `wpA_load_global`, `wpA_store_global`.
* Plain typed pointer accesses: `wpA_load_ptr`, `wpA_store_ptr`.
* Byte-slice accesses: `wpA_store_byte`, `wpA_store_byte_in_slice`.
* Empty-footprint external calls: `wpA_call_ext_emp`.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv castLocal FnSummary IProp)

local stepindex Nat

private theorem encodeVal_byte_ok {k : IntKind} (hk : k = .i8 ∨ k = .u8)
    (bv : BitVec k.bits) {iv : Int} (hto : toAbsVal (.int k bv) = some (.int k iv)) :
    encodeVal (.int k) (.int k bv) = some [.byte (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)] := by
  rcases hk with rfl | rfl
  · simp only [toAbsVal, IntKind.signed, ↓reduceIte, Option.some.injEq, AbsVal.int.injEq, true_and] at hto
    subst hto
    have hbv : (BitVec.ofInt 8 bv.toInt).toNat = bv.toNat := by
      change (BitVec.ofInt IntKind.i8.bits bv.toInt).toNat = bv.toNat
      rw [BitVec.ofInt_toInt]
    have hlt : bv.toNat < 256 := bv.isLt
    change some [MemByte.byte (UInt8.ofNat ((bv.toNat >>> 0) % 256))] =
      some [MemByte.byte (UInt8.ofNat (BitVec.ofInt 8 bv.toInt).toNat)]
    rw [hbv, Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt]
  · simp only [toAbsVal, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      AbsVal.int.injEq, true_and] at hto
    subst hto
    have hbv : (BitVec.ofInt 8 (bv.toNat : Int)).toNat = bv.toNat := by
      rw [BitVec.ofInt_natCast]
      change (BitVec.ofNat IntKind.u8.bits bv.toNat).toNat = bv.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bv.isLt]
    have hlt : bv.toNat < 256 := bv.isLt
    change some [MemByte.byte (UInt8.ofNat ((bv.toNat >>> 0) % 256))] =
      some [MemByte.byte (UInt8.ofNat (BitVec.ofInt 8 (bv.toNat : Int)).toNat)]
    rw [hbv, Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt]

private theorem isAligned_zero_local {blk : Block} {align : Nat} (hpos : 0 < align)
    (hdiv : blk.baseAddr % align = 0) : Mem.isAligned blk 0 align = true := by
  simp only [Mem.isAligned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨by decide, hpos⟩, by simpa using hdiv⟩

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

/-! ## `lift` combinators -/

/-- The empty heaplet fragment can always be created by a basic update. -/
theorem ownFrag_empty_bupd : ⊢ iprop(|==> ownFrag (GF := GF) Heaplet.empty) := by
  unfold ownFrag fragAt
  exact iOwn_unit (F := HeapF) (γ := CGS.γ (GF := GF)) (ε := UORA.unit)

/-- `lift (· = Heaplet.empty)` can always be created by a basic update. -/
theorem lift_emp_bupd : ⊢ iprop(|==> lift (GF := GF) (fun h => h = Heaplet.empty)) := by
  refine ownFrag_empty_bupd.trans (bupd_mono ?_)
  iintro H
  unfold lift
  iexists Heaplet.empty; iframe; ipureintro; rfl

/-- Basic updates can be eliminated at the head of `wpA`. -/
theorem wpA_bupd {K k : List ContItem} {c : Frame} {s : Stmt} {tysL : List (String × CTy)}
    {env : AbsEnv} {blks : List BlockId} {Q : Stmt → Frame → IProp GF} :
    iprop(|==> wpA prog ext K c s k tysL env blks Q) ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA wpC
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply fupd_wp
  imod H
  imodintro
  iapply H $$ %loc %addr %tys %sblks %hl %rest %Φ Hk

/-- `lift` distributes over a pure premise on the left of `IProp.sep`. -/
theorem lift_pure_sep (φ : Prop) (P : Heaplet → Prop) :
    lift (GF := GF) (@IProp.sep Heaplet _ (@IProp.pure Heaplet _ φ) P) ⊣⊢ iprop(⌜φ⌝ ∗ lift P) := by
  unfold lift
  constructor
  · iintro ⟨%h, %hp, Hf⟩
    obtain ⟨h1, h2, _, rfl, ⟨hφ, rfl⟩, hP⟩ := hp
    rw [show Interface.SepAlg.op Interface.SepAlg.emp h2 = h2 from Heaplet.op_emp_left h2]
    isplitr
    · ipureintro; exact hφ
    · iexists h2; iframe; ipureintro; exact hP
  · iintro ⟨%hφ, %h, %hP, Hf⟩
    iexists h; iframe
    ipureintro
    exact ⟨Heaplet.empty, h, Heaplet.compat_emp_left h, (Heaplet.op_emp_left h).symm,
      ⟨hφ, rfl⟩, hP⟩

/-- `lift` pulls a pure conjunct out to Iris. -/
theorem lift_and_pure (φ : Prop) (P : Heaplet → Prop) :
    lift (GF := GF) (fun h => φ ∧ P h) ⊣⊢ iprop(⌜φ⌝ ∗ lift P) := by
  unfold lift
  constructor
  · iintro ⟨%h, %hp, Hf⟩
    isplitr
    · ipureintro; exact hp.1
    · iexists h; iframe; ipureintro; exact hp.2
  · iintro ⟨%hφ, %h, %hP, Hf⟩
    iexists h; iframe; ipureintro; exact ⟨hφ, hP⟩

/-- `lift` commutes with disjunction. -/
theorem lift_or (P Q : Heaplet → Prop) :
    lift (GF := GF) (fun h => P h ∨ Q h) ⊣⊢ iprop(lift P ∨ lift Q) := by
  unfold lift
  constructor
  · iintro ⟨%h, %hp, Hf⟩
    rcases hp with hP | hQ
    · ileft; iexists h; iframe; ipureintro; exact hP
    · iright; iexists h; iframe; ipureintro; exact hQ
  · iintro (⟨%h, %hP, Hf⟩ | ⟨%h, %hQ, Hf⟩)
    · iexists h; iframe; ipureintro; exact .inl hP
    · iexists h; iframe; ipureintro; exact .inr hQ

/-- `lift` commutes with existential quantification. -/
theorem lift_exists {α : Type} (P : α → Heaplet → Prop) :
    lift (GF := GF) (fun h => ∃ x, P x h) ⊣⊢ iprop(∃ x, lift (P x)) := by
  unfold lift
  constructor
  · iintro ⟨%h, %hp, Hf⟩
    obtain ⟨x, hP⟩ := hp
    iexists x, h; iframe; ipureintro; exact hP
  · iintro ⟨%x, %h, %hP, Hf⟩
    iexists h; iframe; ipureintro; exact ⟨x, hP⟩

/-- Splitting and merging a `c99ByteSlice` in Iris. -/
theorem lift_byteSlice_split (b : Nat) (off : Int) (xs ys : List (Option UInt8)) :
    lift (GF := GF) (c99ByteSlice b off (xs ++ ys)) ⊣⊢
      iprop(lift (c99ByteSlice b off xs) ∗ lift (c99ByteSlice b (off + xs.length) ys)) := by
  constructor
  · exact (lift_mono (c99ByteSlice_split b off xs ys)).trans (lift_sep _ _).mp
  · exact (lift_sep _ _).mpr.trans (lift_mono (c99ByteSlice_merge b off xs ys))

/-- Weakening a `c99ByteSlice` to uninitialized bytes. -/
theorem lift_byteSlice_weaken (b : Nat) (off : Int) (bs : List (Option UInt8)) :
    lift (GF := GF) (c99ByteSlice b off bs) ⊢
      lift (c99ByteSlice b off (List.replicate bs.length none)) := by
  have h : bs.map (fun _ => (none : Option UInt8)) = List.replicate bs.length none :=
    List.map_const'
  rw [← h]
  exact lift_mono (c99ByteSlice_weaken b off bs)

theorem lift_validPtr_livePtr (p : AbsVal) :
    lift (GF := GF) (c99ValidPtr p) ⊢ lift (c99LivePtr p) :=
  lift_mono (c99ValidPtr_livePtr p)

theorem lift_blockOwned_writable (b : Nat) (dom : AllocDomain) (sz : Nat) :
    lift (GF := GF) (c99BlockOwned b dom sz) ⊢ lift (c99WritableBlock b sz) :=
  lift_mono (c99BlockOwned_writable b dom sz)

theorem lift_writable_readable (b sz : Nat) :
    lift (GF := GF) (c99WritableBlock b sz) ⊢ lift (c99ReadableBlock b sz) :=
  lift_mono (c99Writable_readable b sz)

theorem lift_readable_livePtr {b sz : Nat} {off : Int} {lo hi : Nat}
    (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat ≤ hi) (hsz : hi ≤ sz) :
    lift (GF := GF) (c99ReadableBlock b sz) ⊢ lift (c99LivePtr (.ptr b off lo hi)) :=
  lift_mono (c99Readable_livePtr b sz off lo hi hoff hlo hhi hsz)

theorem lift_blockOwned_livePtr {b : Nat} {dom : AllocDomain} {sz : Nat} {off : Int} {lo hi : Nat}
    (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat ≤ hi) (hsz : hi ≤ sz) :
    lift (GF := GF) (c99BlockOwned b dom sz) ⊢ lift (c99LivePtr (.ptr b off lo hi)) :=
  (lift_blockOwned_writable b dom sz).trans
    ((lift_writable_readable b sz).trans (lift_readable_livePtr hoff hlo hhi hsz))

/-! ## Block metadata as `Reads` facts -/

/-- Block `b` is allocated with size `sz`, writable, and has no read-only ranges. -/
def WritableAt {prog : Program} (b sz : Nat) (σ : CState prog) : Prop :=
  ∃ blk, σ.m.blocks b = some blk ∧ blk.size = sz ∧ blk.perm = .rw ∧ blk.roRanges = []

/-- Block `b` is allocated with size `sz`. -/
def ReadableAt {prog : Program} (b sz : Nat) (σ : CState prog) : Prop :=
  ∃ blk, σ.m.blocks b = some blk ∧ blk.size = sz

theorem reads_writable {b sz : Nat} :
    lift (GF := GF) (c99WritableBlock b sz) ⊢ Reads (prog := prog) (WritableAt b sz) :=
  reads_lift fun _ _ _ hw hop => holds_of_c99WritableBlock hop.2.1 hw

theorem reads_writable_of_owned {b : Nat} {dom : AllocDomain} {sz : Nat} :
    lift (GF := GF) (c99BlockOwned b dom sz) ⊢ Reads (prog := prog) (WritableAt b sz) :=
  (lift_blockOwned_writable b dom sz).trans reads_writable

theorem reads_readable {b sz : Nat} :
    lift (GF := GF) (c99ReadableBlock b sz) ⊢ Reads (prog := prog) (ReadableAt b sz) :=
  reads_lift fun _ _ _ hr hop => holds_of_c99ReadableBlock hop.2.1 hr

theorem reads_readable_of_owned {b : Nat} {dom : AllocDomain} {sz : Nat} :
    lift (GF := GF) (c99BlockOwned b dom sz) ⊢ Reads (prog := prog) (ReadableAt b sz) :=
  (lift_blockOwned_writable b dom sz).trans ((lift_writable_readable b sz).trans reads_readable)

theorem reads_live_of_owned {b : Nat} {dom : AllocDomain} {sz hi : Nat} (hhi : hi ≤ sz) :
    lift (GF := GF) (c99BlockOwned b dom sz) ⊢ Reads (prog := prog) (LiveAt b hi) :=
  reads_readable_of_owned.trans (reads_mono fun _ ⟨blk, hblk, hsz⟩ => ⟨blk, hblk, by omega⟩)

theorem reads_live_of_readable {b sz hi : Nat} (hhi : hi ≤ sz) :
    lift (GF := GF) (c99ReadableBlock b sz) ⊢ Reads (prog := prog) (LiveAt b hi) :=
  reads_readable.trans (reads_mono fun _ ⟨blk, hblk, hsz⟩ => ⟨blk, hblk, by omega⟩)

theorem reads_live_of_valid {b : Nat} {off : Int} {lo hi : Nat} :
    lift (GF := GF) (c99ValidPtr (.ptr b off lo hi)) ⊢ Reads (prog := prog) (LiveAt b hi) :=
  (lift_validPtr_livePtr _).trans reads_live

theorem reads_live_of_shared {b sz hi : Nat} {w : Bool} (hhi : hi ≤ sz) :
    lift (GF := GF) (c99SharedBlock b sz w) ⊢ Reads (prog := prog) (LiveAt b hi) :=
  (lift_mono (c99SharedBlock_readable b sz w)).trans (reads_live_of_readable hhi)

/-! ## Compositional `evalA` for casts and pointer arithmetic -/

variable {env : AbsEnv}

/-- Casting an evaluated expression (other than a cast through an integer type). -/
theorem evalA_cast {e : Expr} {target : CTy} {v v' : AbsVal}
    (hnc : (match e with | .cast (.int _) _ => false | _ => true) = true)
    (hc : Interface.PureEval.evalCast target v = some v') :
    evalA (GF := GF) prog env e v ⊢ evalA prog env (.cast target e) v' := by
  refine reads_mono fun σ h loc addr hag haddr => ?_
  obtain ⟨sv, hev, hto⟩ := h loc addr hag haddr
  obtain ⟨sv', hcs, hto'⟩ := pureCast_sound hto hc
  have hm : Eval.evalCastMem σ.m target sv = some sv' := by
    unfold Eval.evalCastMem
    cases hu : target.unqual with
    | int _ =>
      cases sv with
      | ptr _ _ _ =>
        simp only [toAbsVal, Option.some.injEq] at hto; subst hto
        simp [Interface.PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc
      | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ => exact hcs
    | void | bool | flt _ | ptr _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _ | const_ _ =>
      exact hcs
  have heq : Eval.evalExpr prog loc addr σ.g σ.m (.cast target e) =
      (Eval.evalExpr prog loc addr σ.g σ.m e).bind (Eval.evalCastMem σ.m target) := by
    cases e with
    | cast ty inner =>
      cases ty with
      | int _ => cases hnc
      | void | bool | flt _ | ptr _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _
      | const_ _ => rfl
    | intLit _ _ | fltLit _ _ | nullPtr _ | var _ _ | addrOfLocal _ _ | addrOfGlobal _ _
    | addrOfFn _ _ _ _ | strLit _ | unary _ _ _ | binary _ _ _ _ | ptrAdd _ _ _ | ptrDiff _ _ _
    | fieldAddr _ _ _ | vaArg _ _ => rfl
  exact ⟨sv', by rw [heq, hev]; exact hm, hto'⟩

/-- Pointer-to-64-bit-integer-to-pointer round-trip cast (`CURL_UNCONST(p)`), when the pointer
points into a live block. -/
theorem evalA_unconst_ptr {e : Expr} {target pt : CTy} {k : IntKind}
    {b : Nat} {off : Int} {lo hi : Nat}
    (ht : target.unqual = .ptr pt) (hk : k.bits = 64) :
    iprop(evalA (GF := GF) prog env e (.ptr b off lo hi) ∧ Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.cast target (.cast (.int k) e)) (.ptr b off lo hi) := by
  refine reads_and.trans (reads_mono fun σ ⟨he, ⟨blk, hblk, _⟩⟩ loc addr hag haddr => ?_)
  obtain ⟨sv, hev, hto⟩ := he loc addr hag haddr
  cases sv with
  | ptr b' o s =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at hto
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hto
    refine ⟨.ptr b' o s, ?_, rfl⟩
    simp [Eval.evalExpr, hev, ht, hk, hblk]
  | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ =>
    simp [toAbsVal] at hto

/-- Pointer-to-64-bit-integer-to-pointer round-trip cast on `NULL`. -/
theorem evalA_unconst_null {e : Expr} {target pt : CTy} {k : IntKind}
    (ht : target.unqual = .ptr pt) (hk : k.bits = 64) :
    evalA (GF := GF) prog env e .null ⊢ evalA prog env (.cast target (.cast (.int k) e)) .null := by
  refine reads_mono fun σ he loc addr hag haddr => ?_
  obtain ⟨sv, hev, hto⟩ := he loc addr hag haddr
  cases sv with
  | null => exact ⟨.null, by simp [Eval.evalExpr, hev, ht, hk], rfl⟩
  | void | bool _ | int _ _ | flt _ | ptr _ _ _ | fnPtr _ _ | undef | agg _ =>
    simp [toAbsVal] at hto

/-- Pointer arithmetic `base + idx` backed by a live block bound. -/
theorem evalA_ptrAdd {base idx : Expr} {elemTy : CTy} {b : Nat} {off iv : Int} {lo hi : Nat}
    {k : IntKind} {res : AbsVal}
    (hadd : Interface.PureEval.evalPtrAdd prog.tags (.ptr b off lo hi) elemTy iv = some res) :
    iprop((evalA (GF := GF) prog env base (.ptr b off lo hi) ∧
        evalA prog env idx (.int k iv)) ∧ Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.ptrAdd base elemTy idx) res := by
  refine (and_mono_left reads_and).trans (reads_and.trans (reads_mono fun σ ⟨⟨hb, hi'⟩, ⟨blk, hblk, hbsz⟩⟩ loc addr hag haddr => ?_))
  obtain ⟨svB, hevB, htoB⟩ := hb loc addr hag haddr
  obtain ⟨svI, hevI, htoI⟩ := hi' loc addr hag haddr
  have hasI : Eval.valAsInt? svI = some (k, iv) := asInt_sound htoI rfl
  obtain ⟨svR, hpa, htoR⟩ := evalPtrAdd_sound htoB rfl hblk hbsz hadd
  exact ⟨svR, by simp [Eval.evalExpr, hevB, hevI, hasI, hpa], htoR⟩

/-- Byte pointer addition `base + idx` for pure `base` and `idx`. -/
theorem evalA_ptrAdd_byte {base idx : Expr} {ek : IntKind} {b : Nat} {off iv : Int} {lo hi : Nat}
    {k : IntKind}
    (hek : ek = .i8 ∨ ek = .u8)
    (hb : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hi' : Interface.PureEval.evalExpr env idx = some (.int k iv))
    (h0 : 0 ≤ off + iv) (h63 : off + iv < 2 ^ 63)
    (hlo : lo ≤ (off + iv).toNat) (hhi : (off + iv).toNat ≤ hi) :
    Reads (GF := GF) (LiveAt (prog := prog) b hi) ⊢
      evalA prog env (.ptrAdd base (.int ek) idx) (.ptr b (off + iv) lo hi) := by
  have hadd : Interface.PureEval.evalPtrAdd prog.tags (.ptr b off lo hi) (.int ek) iv =
      some (.ptr b (off + iv) lo hi) := by
    have hsz : sizeofTy prog.tags (.int ek) = 1 := by rcases hek with rfl | rfl <;> rfl
    simp only [Interface.PureEval.evalPtrAdd, hsz]
    by_cases hiz : iv = 0
    · subst hiz
      simp only [Int.add_zero] at h0 h63 hlo hhi ⊢
      simp [h0, hlo, hhi]
      omega
    · have hmax : max (1 : Int) (1 : Int) = 1 := by decide
      simp [hmax, h0, hlo, hhi]
      omega
  iintro Hl
  iapply evalA_ptrAdd hadd
  isplit
  · isplit
    · iapply evalA_pure hb
    · iapply evalA_pure hi'
  · iexact Hl

/-! ## Global variable loads and stores -/

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-- `dst = *(&sym)` for a global variable `sym` holding `v`. Non-consuming. -/
theorem wpA_load_global {dst : String} {sym : SymRef} {gty addrTy ty : CTy} {v v' : AbsVal}
    (hty : ty.unqual = gty.unqual) (hc : castLocal tysL dst v = some v') :
    iprop(lift (c99GlobalPointsTo prog.tags sym gty (some v)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst (.addrOfGlobal sym addrTy) ty) k tysL env blks Q := by
  let φ : CState prog → Prop := fun σ =>
    ∃ (b : BlockId) (blk : Block) (sv : Val),
      (∃ gty', σ.g[sym]? = some (b, gty')) ∧
      σ.m.blocks b = some blk ∧
      σ.m.readTyped prog.tags b 0 (Mem.fullSubObj blk) ty = some sv ∧
      toAbsVal sv = some v
  refine .trans (and_mono (reads_lift (φ := φ) fun σ hh F hGP hop => ?_) ?_) (wpA_read φ
    (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update dst v') ?_)
  · rcases hGP with ⟨hszPos, b, bm, bs, hlenBs, hhiBm, halMod, _, ⟨sv, hdec, htoSv⟩, rfl⟩
    obtain ⟨gty', blk, hgl, hblk, hbSz, _, _, hbBase, hrdBytes⟩ :=
      Heaplet.readBytes_ofGlobalBytes hop.2.1 (by rw [hlenBs]; exact hhiBm)
    have hrdTyped : σ.m.readTyped prog.tags b 0 (Mem.fullSubObj blk) ty = some sv := by
      have hrd1 : σ.m.readTyped prog.tags b 0 (Mem.fullSubObj blk) gty = some sv :=
        readTyped_of_decode hblk hszPos
          (isAligned_zero_local (alignofTy_pos prog.tags gty.unqual) (by rwa [hbBase]))
          (by rwa [← hlenBs]) hdec
      simp only [Mem.readTyped, hty] at hrd1 ⊢
      exact hrd1
    exact ⟨b, blk, sv, ⟨gty', hgl⟩, hblk, hrdTyped, htoSv⟩
  · iintro H !> %s' %k' %env' %hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    iexact H
  · intro o σ hφ loc addr tys sblks hl K' rest
    obtain ⟨b, blk, sv, ⟨gty', hgl⟩, hblk, hrdTyped, htoSv⟩ := hφ
    have haddr : Eval.evalExpr prog loc addr σ.g σ.m (.addrOfGlobal sym addrTy) =
        some (.ptr b 0 (Mem.fullSubObj blk)) := by
      simp [Eval.evalExpr, hgl, hblk]
    obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys htoSv hc
    exact ⟨.skip, k, loc.insert dst sv', env.update dst v',
      stepStmt_load_ok haddr hrdTyped hset,
      ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩,
      rfl, rfl, rfl⟩

/-- `*(&sym) = val` for a global variable `sym`. -/
theorem wpA_store_global {sym : SymRef} {gty ty : CTy} {val : Expr}
    {old? : Option AbsVal} {v v' : AbsVal}
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast ty v = some v')
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hnc : !ty.isConst = true) :
    iprop(lift (c99GlobalPointsTo prog.tags sym ty old?) ∗
      ▷ (lift (c99GlobalPointsTo prog.tags sym ty (some v')) -∗
        wpA prog ext K c .skip k tysL env blks Q))
    ⊢ wpA prog ext K c (.store (.addrOfGlobal sym gty) ty val) k tysL env blks Q := by
  iintro H
  iapply wpA_frag (s' := .skip) (k' := k) (fun _ => True) (c99GlobalPointsTo prog.tags sym ty old?)
    (c99GlobalPointsTo prog.tags sym ty (some v')) (by
      intro o σ h F _ hGP hop loc addr' tys sblks hl K' rest
      rcases hGP with ⟨hszPos, b, bm, oldBs, hlenOld, hhiBm, halMod, hpermRw, _, rfl⟩
      obtain ⟨sv, hevV, htoV⟩ := pureEval_sound (prog := prog) (addrLocals := addr') (globals := σ.g)
        (m := σ.m) hl.vals hval
      obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoV hcast
      obtain ⟨newBs, henc⟩ := evalCast_encodeVal prog.tags hszPos htoV hcastSv
      have hlenNew : newBs.length = oldBs.length := (encodeVal_length prog.tags henc).trans hlenOld.symm
      have hdecNew : decodeVal ty newBs = some sv' :=
        decodeVal_encodeVal henc (val_not_f32_of_abs htoSv' hnf)
      have hbmRo : bm.roRanges = [] := (hpermRw hnc).2.trans (constFieldRanges_of_encodeVal prog.tags hnc henc)
      obtain ⟨gty', blk, m', hgl, hblk, _, _, _, hbBase, hwrBytes, hcNew, hholdsNew, hsdEq, hroPres⟩ :=
        Heaplet.writeBytes_ofGlobalBytes hop.1 hop.2.1 (hpermRw hnc).1 hbmRo hlenNew
          (by rw [hlenNew, hlenOld]; exact hhiBm)
      have hal : Mem.isAligned blk 0 (alignofTy prog.tags ty.unqual) = true :=
        isAligned_zero_local (alignofTy_pos prog.tags ty.unqual) (by rwa [hbBase])
      have hwrTyped : σ.m.writeTyped prog.tags b 0 (Mem.fullSubObj blk) ty sv' = some m' :=
        writeTyped_of_encode hnc hblk hal henc hwrBytes
      have haddr : Eval.evalExpr prog loc addr' σ.g σ.m (.addrOfGlobal sym gty) =
          some (.ptr b 0 (Mem.fullSubObj blk)) := by
        simp [Eval.evalExpr, hgl, hblk]
      exact ⟨m', _, stepStmt_store_ok haddr hevV hcastSv hwrTyped,
        ⟨hszPos, b, bm, newBs, encodeVal_length prog.tags henc, hhiBm, halMod, hpermRw,
          ⟨sv', hdecNew, htoSv'⟩, rfl⟩,
        ⟨hcNew, hholdsNew, hop.2.2.1, (fun bs hbs =>
          let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hroPres b' bs hro⟩), hop.2.2.2.2⟩,
        Nat.le_of_eq hsdEq.symm⟩)
  isplit
  · iapply reads_pure (fun _ => trivial)
  · iexact H

/-! ## Plain typed pointer loads and stores -/

/-- `dst = *addr` for a pure pointer expression `addr` and any `Reads (LiveAt b hi)`. -/
theorem wpA_load_ptr_live {dst : String} {addr : Expr} {ty pty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hty : ty.unqual = pty.unqual) (hlo : lo ≤ off.toNat)
    (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi)
    (hc : castLocal tysL dst v = some v') :
    iprop((Reads (LiveAt (prog := prog) b hi) ∧
        lift (c99PointsTo prog.tags b off pty (some v))) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  iintro H
  iapply wpA_load hc (b := b) (off := off) (v := v)
  isplit
  · isplit
    · iapply addrA_ptr hlo hhi
      isplit
      · iapply evalA_pure haddr
      · icases H with ⟨⟨Hl, -⟩, -⟩; iexact Hl
    · icases H with ⟨⟨-, Hp⟩, -⟩
      iapply reads_mono (fun σ => readsTyped_unqual hty)
      iapply reads_pointsTo $$ Hp
  · icases H with ⟨-, H⟩; iexact H

/-- `dst = *addr` for a pure pointer expression `addr` whose subobject fits inside the points-to
slot itself (`hi ≤ off.toNat + sizeofTy`), requiring no separate `c99LivePtr`. -/
theorem wpA_load_ptr_self {dst : String} {addr : Expr} {ty pty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hty : ty.unqual = pty.unqual) (hlo : lo ≤ off.toNat)
    (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi)
    (hhiSelf : hi ≤ off.toNat + sizeofTy prog.tags pty.unqual)
    (hc : castLocal tysL dst v = some v') :
    iprop(lift (c99PointsTo prog.tags b off pty (some v)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  iintro H
  iapply wpA_load_ptr_live haddr hty hlo hhi hc
  isplit
  · isplit
    · icases H with ⟨Hp, -⟩; iapply reads_live_of_pointsTo hhiSelf $$ Hp
    · icases H with ⟨Hp, -⟩; iexact Hp
  · icases H with ⟨-, H⟩; iexact H

/-- `dst = *addr` for a pure pointer expression `addr`. Non-consuming. -/
theorem wpA_load_ptr {dst : String} {addr : Expr} {ty pty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hty : ty.unqual = pty.unqual) (hlo : lo ≤ off.toNat)
    (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi)
    (hc : castLocal tysL dst v = some v') :
    iprop((lift (c99LivePtr (.ptr b off lo hi)) ∧
        lift (c99PointsTo prog.tags b off pty (some v))) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  iintro H
  iapply wpA_load_ptr_live haddr hty hlo hhi hc
  isplit
  · isplit
    · icases H with ⟨⟨Hl, -⟩, -⟩; iapply reads_live $$ Hl
    · icases H with ⟨⟨-, Hp⟩, -⟩; iexact Hp
  · icases H with ⟨-, H⟩; iexact H

/-- `*addr = val` for pure pointer and value expressions and any `Reads (LiveAt b hi)`. -/
theorem wpA_store_ptr_live {addr val : Expr} {ty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast ty v = some v')
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hnc : !ty.isConst = true)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi) :
    iprop(Reads (LiveAt (prog := prog) b hi) ∧
      (lift (c99PointsTo prog.tags b off ty old?) ∗
        ▷ (lift (c99PointsTo prog.tags b off ty (some v')) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr ty val) k tysL env blks Q := by
  iintro H
  iapply wpA_store hcast hnf hnc (b := b) (off := off) (old? := old?) (v := v)
  isplit
  · isplit
    · iapply addrA_ptr hlo hhi
      isplit
      · iapply evalA_pure haddr
      · icases H with ⟨Hl, -⟩; iexact Hl
    · iapply evalA_pure hval
  · icases H with ⟨-, H⟩; iexact H

/-- `*addr = val` for pure pointer and value expressions whose subobject fits inside the points-to
slot itself (`hi ≤ off.toNat + sizeofTy`), requiring no separate `c99LivePtr`. -/
theorem wpA_store_ptr_self {addr val : Expr} {ty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast ty v = some v')
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hnc : !ty.isConst = true)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi)
    (hhiSelf : hi ≤ off.toNat + sizeofTy prog.tags ty.unqual) :
    iprop(lift (c99PointsTo prog.tags b off ty old?) ∗
      ▷ (lift (c99PointsTo prog.tags b off ty (some v')) -∗
        wpA prog ext K c .skip k tysL env blks Q))
    ⊢ wpA prog ext K c (.store addr ty val) k tysL env blks Q := by
  iintro ⟨Hp, Hk⟩
  iapply wpA_store_ptr_live haddr hval hcast hnf hnc hlo hhi
  isplit
  · iapply reads_live_of_pointsTo hhiSelf $$ Hp
  · iframe

/-- `*addr = val` for pure pointer and value expressions. -/
theorem wpA_store_ptr {addr val : Expr} {ty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast ty v = some v')
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hnc : !ty.isConst = true)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi) :
    iprop(lift (c99LivePtr (.ptr b off lo hi)) ∧
      (lift (c99PointsTo prog.tags b off ty old?) ∗
        ▷ (lift (c99PointsTo prog.tags b off ty (some v')) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr ty val) k tysL env blks Q := by
  iintro H
  iapply wpA_store_ptr_live haddr hval hcast hnf hnc hlo hhi
  isplit
  · icases H with ⟨Hl, -⟩; iapply reads_live $$ Hl
  · icases H with ⟨-, H⟩; iexact H

/-! ## Byte-slice stores -/

/-- Single-byte store (`i8`/`u8`) into a singleton `c99ByteSlice b off [oldB?]`. -/
theorem wpA_store_byte {addr val : Expr} {ik : IntKind}
    {b : Nat} {off : Int} {lo hi sz : Nat} {oldB? : Option UInt8} {v : AbsVal} {iv : Int}
    (hik : ik = .i8 ∨ ik = .u8)
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik iv))
    (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + 1 ≤ hi) (hsz : hi ≤ sz) :
    iprop((evalA prog env addr (.ptr b off lo hi) ∧ Reads (WritableAt (prog := prog) b sz)) ∧
      (lift (c99ByteSlice b off [oldB?]) ∗
        ▷ (lift (c99ByteSlice b off [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)]) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr (.int ik) val) k tysL env blks Q := by
  refine .trans (and_mono_left reads_and) (wpA_frag _ _ _ ?_)
  intro o σ h F ⟨haddr, ⟨blk, hblk, hbSz, hblkRw, hblkRo⟩⟩ hSl hop loc addr' tys sblks hl K' rest
  obtain ⟨svA, hevA, htoA⟩ := haddr loc addr' hl.vals hl.addrs
  obtain ⟨so, sub, rfl, rfl, rfl, rfl⟩ := toAbsVal_ptr htoA
  rcases hSl with ⟨_, oldRaw, ⟨hrLen, _⟩, rfl⟩
  obtain ⟨sv, hevV, htoV⟩ := pureEval_sound (prog := prog) (addrLocals := addr') (globals := σ.g)
    (m := σ.m) hl.vals hval
  obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoV hcast
  cases sv' with
  | int k' bv =>
    have hkEq : k' = ik := by
      simp only [toAbsVal, Option.some.injEq, AbsVal.int.injEq] at htoSv'; exact htoSv'.1
    subst hkEq
    let newByte : UInt8 := UInt8.ofNat (BitVec.ofInt 8 iv).toNat
    have henc : encodeVal (.int k') (.int k' bv) = some [.byte newByte] :=
      encodeVal_byte_ok hik bv htoSv'
    obtain ⟨m', hwrBytes, hcNew, hholdsNew, hsdEq, hroPres⟩ :=
      Heaplet.writeBytes_ofBytesOnly (oldBs := oldRaw) (newBs := [.byte newByte])
        hblk hblkRw hblkRo hop.1 hop.2.1 (by simpa using hrLen.symm)
        (sub := sub) hlo hhi (by omega)
    have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat hoff
    have hal1 : alignofTy prog.tags (CTy.int k').unqual = 1 := by
      rcases hik with rfl | rfl <;> rfl
    have hal : Mem.isAligned blk so (alignofTy prog.tags (CTy.int k').unqual) = true := by
      rw [hal1]; simp [Mem.isAligned, hoff, Nat.mod_one]
    have hwrTyped : σ.m.writeTyped prog.tags b so sub (.int k') (.int k' bv) = some m' :=
      writeTyped_of_encode (by simp [CTy.isConst]) hblk hal henc (by rw [hsoEq]; exact hwrBytes)
    refine ⟨m', _, stepStmt_store_ok hevA hevV hcastSv hwrTyped,
      ⟨hoff, [.byte newByte], ⟨rfl, fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; rfl⟩, rfl⟩,
      ⟨hcNew, hholdsNew, hop.2.2.1, (fun bs hbs =>
        let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hroPres b' bs hro⟩), hop.2.2.2.2⟩,
      Nat.le_of_eq hsdEq.symm⟩
  | void | bool _ | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef | agg _ =>
    simp [toAbsVal] at htoSv'

/-- Single-byte store (`i8`/`u8`) at index `idx` inside a full `c99ByteSlice b baseOff fullBs`.
`Reads (WritableAt b sz)` is non-consuming (e.g. from `c99BlockOwned` or `c99WritableBlock`). -/
theorem wpA_store_byte_in_slice {addr val : Expr} {ik : IntKind}
    {b : Nat} {baseOff : Int} {idx lo hi sz : Nat} {fullBs : List (Option UInt8)}
    {v : AbsVal} {iv : Int}
    (hik : ik = .i8 ∨ ik = .u8)
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik iv))
    (hbase : 0 ≤ baseOff)
    (hlo : lo ≤ baseOff.toNat + idx) (hhi : baseOff.toNat + idx + 1 ≤ hi) (hsz : hi ≤ sz)
    (hidx : idx < fullBs.length) :
    iprop((evalA prog env addr (.ptr b (baseOff + idx) lo hi) ∧ Reads (WritableAt (prog := prog) b sz)) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take idx ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)] ++
                fullBs.drop (idx + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr (.int ik) val) k tysL env blks Q := by
  have hsplit : fullBs = (fullBs.take idx ++ [fullBs[idx]]) ++ fullBs.drop (idx + 1) := by
    have h1 : fullBs.take idx ++ fullBs.drop idx = fullBs := List.take_append_drop idx fullBs
    have h2 : fullBs.drop idx = fullBs[idx] :: fullBs.drop (idx + 1) :=
      List.drop_eq_getElem_cons hidx
    rw [List.append_assoc, List.singleton_append, ← h2, h1]
  have hlenTake : (fullBs.take idx).length = idx := List.length_take_of_le (by omega)
  have hoffNonneg : 0 ≤ baseOff + (idx : Int) := by omega
  have htoNat : (baseOff + (idx : Int)).toNat = baseOff.toNat + idx := by omega
  iintro H
  iapply wpA_store_byte (b := b) (off := baseOff + idx) (lo := lo) (hi := hi) (sz := sz)
    (oldB? := fullBs[idx]) hik hval hcast hoffNonneg (by rw [htoNat]; exact hlo)
    (by rw [htoNat]; exact hhi) hsz
  isplit
  · icases H with ⟨H, -⟩
    iexact H
  · icases H with ⟨-, ⟨Hbs, Hk⟩⟩
    ihave Hbs := lift_mono (fun h hh => hsplit ▸ hh) $$ Hbs
    icases (lift_byteSlice_split b baseOff (fullBs.take idx ++ [fullBs[idx]])
      (fullBs.drop (idx + 1))).mp $$ Hbs with ⟨HpreMid, Hpost⟩
    icases (lift_byteSlice_split b baseOff (fullBs.take idx) [fullBs[idx]]).mp $$ HpreMid
      with ⟨Hpre, Hmid⟩
    rw [hlenTake]
    isplitl [Hmid]
    · iexact Hmid
    · iintro !> Hmid'
      iapply Hk
      iapply (lift_byteSlice_split b baseOff
        (fullBs.take idx ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)])
        (fullBs.drop (idx + 1))).mpr
      isplitr [Hpost]
      · iapply (lift_byteSlice_split b baseOff (fullBs.take idx)
          [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)]).mpr
        rw [hlenTake]
        iframe
      · have hlen1 : (fullBs.take idx ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)]).length =
            (fullBs.take idx ++ [fullBs[idx]]).length := by simp; omega
        rw [hlen1]
        iexact Hpost

/-! ## External call with empty heap precondition -/

/-- Call of an external function whose precondition holds of the empty heaplet
(such as `malloc`, `calloc`, `free(NULL)`, or `realloc(NULL, n)`): no heap fragment needs to be
supplied by the caller. -/
theorem wpA_call_ext_emp {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {argVals : List AbsVal} (S : FnSummary Heaplet)
    (hnfn : prog.findFn? sym = none)
    (hext : c99ExtValid (extRel ext) sym.name S)
    (hlen : if va then ptys.length ≤ argVals.length else argVals.length = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hdst : ∀ rv h', S.post argVals rv h' → ∃ env', bindRet tysL env dst? rv = some env')
    (hemp : S.pre argVals Heaplet.empty) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args argVals) ∧
      ▷ (∀ rv env', ⌜bindRet tysL env dst? rv = some env'⌝ -∗
        lift (S.post argVals rv) -∗ wpA prog ext K c .skip k tysL env' blks Q))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_bupd
  imod lift_emp_bupd with Hemp
  imodintro
  iapply wpA_call_ext S hnfn hext hlen hcast hdst
  isplit
  · icases H with ⟨H, -⟩
    iexact H
  · icases H with ⟨-, H⟩
    isplitl [Hemp]
    · iapply lift_mono (fun h (heq : h = Heaplet.empty) => heq ▸ hemp) $$ Hemp
    · iexact H

/-! ## Iris-native libc WP rules (`malloc`, `free`, `realloc`, `memcpy`, `memmove`, `memset`, `strlen`)

Polymorphic over `AllocAxioms` / `MemStrAxioms` (no dependency on `Libc`), so project proofs use
them directly without unfolding `FnSummary`, `c99Logic`, `bindRet`, or `lift_sep` boilerplate. -/

open Logic.Interface.Libc in
/-- `dst = malloc(n)`: splits into OOM (`dst = NULL`) and fresh block `(bNew, n)` branches. -/
theorem wpA_malloc {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {n : Nat} {nv : Int}
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "malloc") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 1 else 1 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.int .u64 nv].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hnv : nv = (n : Int)) (hn63 : n < 2 ^ 63)
    (hdstNull : castLocal tysL dst .null = some .null)
    (hdstPtr : ∀ bNew, castLocal tysL dst (.ptr bNew 0 0 n) = some (.ptr bNew 0 0 n)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.int .u64 nv]) ∧
      ▷ (wpA prog ext K c .skip k tysL (env.update dst .null) blks Q ∧
        (∀ bNew, lift (c99BlockOwned bNew .libcHeap n) -∗
          lift (c99ByteSlice bNew 0 (List.replicate n none)) -∗
          wpA prog ext K c .skip k tysL (env.update dst (.ptr bNew 0 0 n)) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  subst hnv
  have hdst : ∀ rv h', (mallocSummary (c99Logic (extRel ext))).post
      [.int .u64 n] rv h' → ∃ env', bindRet tysL env (some dst) rv = some env' := by
    intro rv h' hp
    dsimp only [mallocSummary, c99Logic] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨bNew, rfl, _⟩
    · exact ⟨env.update dst .null, by simp [bindRet, hdstNull]⟩
    · simp only [Int.toNat_natCast]
      exact ⟨env.update dst (.ptr bNew 0 0 n), by simp [bindRet, hdstPtr]⟩
  iintro H
  iapply wpA_call_ext_emp (mallocSummary (c99Logic (extRel ext))) hnfn
    (hname ▸ hAlloc.hMalloc) hlen hcast hdst ⟨⟨n, rfl, hn63⟩, rfl⟩
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, Hk⟩
    iintro !> %rv %env' %hbr Hpost
    dsimp only [mallocSummary, c99Logic]
    icases (lift_or _ _).mp $$ Hpost with ⟨Hnull | Hptr⟩
    · icases (lift_and_pure _ _).mp $$ Hnull with ⟨%hrv, -⟩
      subst hrv
      simp only [bindRet, hdstNull, Option.map_some, Option.some.injEq] at hbr; subst hbr
      icases Hk with ⟨Hoom, -⟩; iexact Hoom
    · icases (lift_exists _).mp $$ Hptr with ⟨%bNew, Hptr⟩
      icases (lift_and_pure _ _).mp $$ Hptr with ⟨%hrv, Hnew⟩
      simp only [Int.toNat_natCast] at hrv
      subst hrv
      simp only [bindRet, hdstPtr, Option.map_some, Option.some.injEq] at hbr; subst hbr
      have hnorm : lift (GF := GF) (@Logic.Interface.IProp.sep Heaplet _
          (c99BlockOwned bNew .libcHeap (n : Int).toNat)
          (c99ByteSlice bNew 0 (List.replicate (n : Int).toNat none))) ⊢
          iprop(lift (c99BlockOwned bNew .libcHeap n) ∗
            lift (c99ByteSlice bNew 0 (List.replicate n none))) := by
        simp only [Int.toNat_natCast]; exact (lift_sep _ _).mp
      icases hnorm $$ Hnew with ⟨Hown, Hbs⟩
      icases Hk with ⟨-, Hok⟩
      iapply Hok $$ %bNew Hown Hbs

open Logic.Interface.Libc in
/-- `free(NULL)`: consumes no heap resources and steps directly to `.skip`. -/
theorem wpA_free_null {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "free") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 1 else 1 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.null].take ptys.length) →
      Interface.PureEval.evalCast t v = some v) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.null]) ∧
      ▷ wpA prog ext K c .skip k tysL env blks Q)
    ⊢ wpA prog ext K c (.call none callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_call_ext_emp (freeSummary (c99Logic (extRel ext)) 0 []) hnfn
    (hname ▸ hAlloc.hFree 0 []) hlen hcast (fun _ _ _ => ⟨env, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, H⟩
    iintro !> %rv %env' %hbr -
    obtain rfl := Option.some.inj hbr.symm
    iexact H

open Logic.Interface.Libc in
/-- `free(ptr)`: consumes an owned `.libcHeap` block with its full byte slice. -/
theorem wpA_free_block {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {b lo hi sz : Nat} {bs : List (Option UInt8)}
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "free") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 1 else 1 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr b 0 lo hi].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hbs : bs.length = sz) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.ptr b 0 lo hi]) ∧
      (lift (c99BlockOwned b .libcHeap sz) ∗ lift (c99ByteSlice b 0 bs) ∗
        ▷ wpA prog ext K c .skip k tysL env blks Q))
    ⊢ wpA prog ext K c (.call none callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_call_ext (freeSummary (c99Logic (extRel ext)) sz bs) hnfn
    (hname ▸ hAlloc.hFree sz bs) hlen hcast (fun _ _ _ => ⟨env, rfl⟩)
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Hown, Hbs, Hk⟩⟩
    isplitl [Hown Hbs]
    · have hpre : ∀ h, (@Logic.Interface.IProp.sep Heaplet _
          (c99BlockOwned b .libcHeap sz) (c99ByteSlice b 0 bs)) h →
          (freeSummary (c99Logic (extRel ext)) sz bs).pre [.ptr b 0 lo hi] h :=
        fun _ hh => Or.inr ⟨b, lo, hi, rfl, hbs, hh⟩
      iapply lift_mono hpre
      iapply (lift_sep _ _).mpr; iframe
    · iintro !> %rv %env' %hbr -
      obtain rfl := Option.some.inj hbr.symm
      iexact Hk

open Logic.Interface.Libc in
/-- `dst = realloc(NULL, n)`: splits into OOM (`dst = NULL`) and fresh block `(bNew, n)` branches. -/
theorem wpA_realloc_null {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {n : Nat}
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "realloc") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.null, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hn63 : n < 2 ^ 63)
    (hdstNull : castLocal tysL dst .null = some .null)
    (hdstPtr : ∀ bNew, castLocal tysL dst (.ptr bNew 0 0 n) = some (.ptr bNew 0 0 n)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.null, .int .u64 n]) ∧
      ▷ (wpA prog ext K c .skip k tysL (env.update dst .null) blks Q ∧
        (∀ bNew, lift (c99BlockOwned bNew .libcHeap n) -∗
          lift (c99ByteSlice bNew 0 (List.replicate n none)) -∗
          wpA prog ext K c .skip k tysL (env.update dst (.ptr bNew 0 0 n)) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  have hdst : ∀ rv h', (reallocSummary (c99Logic (extRel ext)) 0 []).post
      [.null, .int .u64 n] rv h' → ∃ env', bindRet tysL env (some dst) rv = some env' := by
    intro rv h' hp
    dsimp only [reallocSummary, c99Logic] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨bNew, rfl, _⟩
    · exact ⟨env.update dst .null, by simp [bindRet, hdstNull]⟩
    · simp only [Int.toNat_natCast]
      exact ⟨env.update dst (.ptr bNew 0 0 n), by simp [bindRet, hdstPtr]⟩
  iintro H
  iapply wpA_call_ext_emp (reallocSummary (c99Logic (extRel ext)) 0 []) hnfn
    (hname ▸ hAlloc.hRealloc 0 []) hlen hcast hdst (Or.inl ⟨n, rfl, hn63, rfl⟩)
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, Hk⟩
    iintro !> %rv %env' %hbr Hpost
    dsimp only [reallocSummary, c99Logic]
    icases (lift_or _ _).mp $$ Hpost with ⟨Hnull | Hptr⟩
    · icases (lift_and_pure _ _).mp $$ Hnull with ⟨%hrv, -⟩
      subst hrv
      simp only [bindRet, hdstNull, Option.map_some, Option.some.injEq] at hbr; subst hbr
      icases Hk with ⟨Hoom, -⟩; iexact Hoom
    · icases (lift_exists _).mp $$ Hptr with ⟨%bNew, Hptr⟩
      icases (lift_and_pure _ _).mp $$ Hptr with ⟨%hrv, Hnew⟩
      simp only [Int.toNat_natCast] at hrv
      subst hrv
      simp only [bindRet, hdstPtr, Option.map_some, Option.some.injEq] at hbr; subst hbr
      have hnorm : lift (GF := GF) (@Logic.Interface.IProp.sep Heaplet _
          (c99BlockOwned bNew .libcHeap (n : Int).toNat)
          (c99ByteSlice bNew 0 (List.replicate (n : Int).toNat none))) ⊢
          iprop(lift (c99BlockOwned bNew .libcHeap n) ∗
            lift (c99ByteSlice bNew 0 (List.replicate n none))) := by
        simp only [Int.toNat_natCast]; exact (lift_sep _ _).mp
      icases hnorm $$ Hnew with ⟨Hown, Hbs⟩
      icases Hk with ⟨-, Hok⟩
      iapply Hok $$ %bNew Hown Hbs

open Logic.Interface.Libc in
/-- `dst = realloc(ptr, n)`: splits into OOM (old block preserved) and resized fresh block branches. -/
theorem wpA_realloc_block {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {bOld lo hi oldSz n : Nat}
    {oldBs : List (Option UInt8)}
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "realloc") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr bOld 0 lo hi, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hnPos : 0 < n) (hn63 : n < 2 ^ 63) (holdLen : oldBs.length = oldSz)
    (hdstNull : castLocal tysL dst .null = some .null)
    (hdstPtr : ∀ bNew, castLocal tysL dst (.ptr bNew 0 0 n) = some (.ptr bNew 0 0 n)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.ptr bOld 0 lo hi, .int .u64 n]) ∧
      (lift (c99BlockOwned bOld .libcHeap oldSz) ∗ lift (c99ByteSlice bOld 0 oldBs) ∗
        ▷ ((lift (c99BlockOwned bOld .libcHeap oldSz) -∗ lift (c99ByteSlice bOld 0 oldBs) -∗
              wpA prog ext K c .skip k tysL (env.update dst .null) blks Q) ∧
           (∀ bNew, lift (c99BlockOwned bNew .libcHeap n) -∗
              lift (c99ByteSlice bNew 0 (oldBs.take n ++ List.replicate (n - oldSz) none)) -∗
              wpA prog ext K c .skip k tysL (env.update dst (.ptr bNew 0 0 n)) blks Q))))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  have hdst : ∀ rv h', (reallocSummary (c99Logic (extRel ext)) oldSz oldBs).post
      [.ptr bOld 0 lo hi, .int .u64 n] rv h' → ∃ env', bindRet tysL env (some dst) rv = some env' := by
    intro rv h' hp
    dsimp only [reallocSummary, c99Logic] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨bNew, rfl, _⟩
    · exact ⟨env.update dst .null, by simp [bindRet, hdstNull]⟩
    · simp only [Int.toNat_natCast]
      exact ⟨env.update dst (.ptr bNew 0 0 n), by simp [bindRet, hdstPtr]⟩
  iintro H
  iapply wpA_call_ext (reallocSummary (c99Logic (extRel ext)) oldSz oldBs) hnfn
    (hname ▸ hAlloc.hRealloc oldSz oldBs) hlen hcast hdst
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Hown, Hbs, Hk⟩⟩
    isplitl [Hown Hbs]
    · have hpre : ∀ h, (@Logic.Interface.IProp.sep Heaplet _
          (c99BlockOwned bOld .libcHeap oldSz) (c99ByteSlice bOld 0 oldBs)) h →
          (reallocSummary (c99Logic (extRel ext)) oldSz oldBs).pre
            [.ptr bOld 0 lo hi, .int .u64 n] h :=
        fun _ hh => Or.inr ⟨bOld, lo, hi, n, rfl, hnPos, hn63, holdLen, hh⟩
      iapply lift_mono hpre
      iapply (lift_sep _ _).mpr; iframe
    · iintro !> %rv %env' %hbr Hpost
      have hpost_unfold : lift (GF := GF) ((reallocSummary (c99Logic (extRel ext)) oldSz oldBs).post
          [.ptr bOld 0 lo hi, .int .u64 n] rv) ⊢
          lift (fun h =>
            (rv = .null ∧ (@Logic.Interface.IProp.sep Heaplet _
                (c99BlockOwned bOld .libcHeap oldSz) (c99ByteSlice bOld 0 oldBs)) h) ∨
            (∃ b' : Nat, rv = .ptr b' 0 0 (n : Int).toNat ∧ (@Logic.Interface.IProp.sep Heaplet _
                (c99BlockOwned b' .libcHeap (n : Int).toNat)
                (c99ByteSlice b' 0 (oldBs.take (n : Int).toNat ++
                  List.replicate ((n : Int).toNat - oldSz) none))) h)) :=
        lift_mono fun _ h => h
      ihave Hpost := hpost_unfold $$ Hpost
      icases (lift_or _ _).mp $$ Hpost with ⟨Hnull | Hptr⟩
      · icases (lift_and_pure _ _).mp $$ Hnull with ⟨%hrv, Hold⟩
        subst hrv
        simp only [bindRet, hdstNull, Option.map_some, Option.some.injEq] at hbr; subst hbr
        icases (lift_sep _ _).mp $$ Hold with ⟨Hown, Hbs⟩
        icases Hk with ⟨Hoom, -⟩
        iapply Hoom $$ Hown Hbs
      · icases (lift_exists _).mp $$ Hptr with ⟨%bNew, Hptr⟩
        icases (lift_and_pure _ _).mp $$ Hptr with ⟨%hrv, Hnew⟩
        simp only [Int.toNat_natCast] at hrv
        subst hrv
        simp only [bindRet, hdstPtr, Option.map_some, Option.some.injEq] at hbr; subst hbr
        have hnorm : lift (GF := GF) (@Logic.Interface.IProp.sep Heaplet _
            (c99BlockOwned bNew .libcHeap (n : Int).toNat)
            (c99ByteSlice bNew 0 (oldBs.take (n : Int).toNat ++
              List.replicate ((n : Int).toNat - oldSz) none))) ⊢
            iprop(lift (c99BlockOwned bNew .libcHeap n) ∗
              lift (c99ByteSlice bNew 0 (oldBs.take n ++ List.replicate (n - oldSz) none))) := by
          simp only [Int.toNat_natCast]; exact (lift_sep _ _).mp
        icases hnorm $$ Hnew with ⟨Hown, Hbs⟩
        icases Hk with ⟨-, Hok⟩
        iapply Hok $$ %bNew Hown Hbs

open Logic.Interface.Libc in
/-- `memcpy(dst + pfx.length, src, srcBs.length)` into an owned buffer `pfx ++ restBs`:
handles the 3-way slice split, metadata entailment, return binding, and 3-way merge. -/
theorem wpA_memcpy_owned {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {bDst bSrc dlo dhi slo shi dsz ssz dstOff n : Nat} {wSrc : Bool} {offSrc : Int}
    {pfx restBs srcBs : List (Option UInt8)}
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "memcpy") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr bDst dstOff dlo dhi,
        .ptr bSrc offSrc slo shi, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hdstOff : dstOff = pfx.length) (hn : n = srcBs.length)
    (hRestGe : n ≤ restBs.length) (hSrc63 : n < 2 ^ 63)
    (hdlo : dlo ≤ dstOff) (hdhi : dstOff + n ≤ dhi) (hdsz : dhi ≤ dsz)
    (hoffSrc : 0 ≤ offSrc) (hslo : slo ≤ offSrc.toNat)
    (hshi : offSrc.toNat + n ≤ shi) (hssz : shi ≤ ssz)
    {env' : AbsEnv}
    (hret : bindRet tysL env dst? (.ptr bDst dstOff dlo dhi) = some env') :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args
          [.ptr bDst dstOff dlo dhi, .ptr bSrc offSrc slo shi, .int .u64 n]) ∧
      (lift (c99BlockOwned bDst .libcHeap dsz) ∗ lift (c99ByteSlice bDst 0 (pfx ++ restBs)) ∗
       lift (c99SharedBlock bSrc ssz wSrc) ∗ lift (c99ByteSlice bSrc offSrc srcBs) ∗
        ▷ (lift (c99BlockOwned bDst .libcHeap dsz) -∗
           lift (c99ByteSlice bDst 0 (pfx ++ srcBs ++ restBs.drop n)) -∗
           lift (c99SharedBlock bSrc ssz wSrc) -∗
           lift (c99ByteSlice bSrc offSrc srcBs) -∗
           wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  subst hdstOff; subst hn
  let dstOld := restBs.take srcBs.length
  let dstAfter := restBs.drop srcBs.length
  have hSplitR : restBs = dstOld ++ dstAfter := (List.take_append_drop srcBs.length restBs).symm
  have hDstOldLen : dstOld.length = srcBs.length := List.length_take_of_le hRestGe
  let M : Heaplet → Prop :=
    @Logic.Interface.IProp.sep Heaplet _ (c99BlockOwned bDst .libcHeap dsz) (c99SharedBlock bSrc ssz wSrc)
  have hM : ∀ h, M h → c99WritableBlock bDst dsz h ∧ c99ReadableBlock bSrc ssz h := by
    rintro _ ⟨h1, h2, hc, rfl, ho, hs⟩
    exact ⟨c99Writable_mono_left _ _ _ _ hc (c99BlockOwned_writable _ _ _ _ ho),
      c99Readable_mono_right _ _ _ _ hc (c99SharedBlock_readable _ _ _ _ hs)⟩
  let S := memcpySummary (c99Logic (extRel ext)) bDst bSrc dsz ssz pfx.length offSrc dstOld srcBs M
  have hdst : ∀ rv h', S.post [.ptr bDst pfx.length dlo dhi, .ptr bSrc offSrc slo shi,
      .int .u64 srcBs.length] rv h' → ∃ e', bindRet tysL env dst? rv = some e' := by
    intro rv h' hp
    rcases hp with ⟨_, _, _, _, ⟨hhead, _⟩, _⟩
    simp only [List.head?, Option.some.injEq] at hhead; subst hhead
    exact ⟨env', hret⟩
  iintro H
  iapply wpA_call_ext S hnfn (hname ▸ hMem.hMemcpy bDst bSrc dsz ssz pfx.length offSrc dstOld srcBs M hM)
    hlen hcast hdst
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Hown, Hbs, Hsh, Hsrc, Hk⟩⟩
    have hsp : lift (GF := GF) (c99ByteSlice bDst 0 (pfx ++ restBs)) ⊢
        iprop(lift (c99ByteSlice bDst 0 pfx) ∗
          lift (c99ByteSlice bDst pfx.length dstOld) ∗
          lift (c99ByteSlice bDst ((pfx.length : Int) + srcBs.length) dstAfter)) := by
      rw [hSplitR]
      have h1 := (lift_byteSlice_split (GF := GF) bDst 0 pfx (dstOld ++ dstAfter)).mp
      simp only [Int.zero_add] at h1
      have h2 := (lift_byteSlice_split (GF := GF) bDst pfx.length dstOld dstAfter).mp
      simp only [hDstOldLen] at h2
      iintro Hb; icases h1 $$ Hb with ⟨H1, H23⟩
      isplitl [H1]; · iexact H1
      iapply h2; iexact H23
    icases hsp $$ Hbs with ⟨Hpre, Hmid, Hpost⟩
    isplitl [Hown Hsh Hmid Hsrc]
    · dsimp only [S, memcpySummary, c99Logic, M]
      iapply (lift_pure_sep _ _).mpr
      isplitr
      · ipureintro
        exact ⟨dlo, dhi, slo, shi, rfl, hDstOldLen, hSrc63, by omega, by simpa using hdlo,
          by simpa using hdhi, hdsz, hoffSrc, hslo, hshi, hssz⟩
      · iapply (lift_sep _ _).mpr
        isplitl [Hown Hsh]; · iapply (lift_sep _ _).mpr; iframe
        · iapply (lift_sep _ _).mpr; iframe
    · iintro !> %rv %env'' %hbr Hout
      dsimp only [S, memcpySummary, c99Logic, M]
      icases (lift_pure_sep _ _).mp $$ Hout with ⟨%hrv, Hout⟩
      simp only [List.head?, Option.some.injEq] at hrv; subst hrv
      rw [hret] at hbr; obtain rfl := Option.some.inj hbr.symm
      icases (lift_sep _ _).mp $$ Hout with ⟨Hmeta, HbsOut⟩
      icases (lift_sep _ _).mp $$ Hmeta with ⟨Hown, Hsh⟩
      icases (lift_sep _ _).mp $$ HbsOut with ⟨Hmid, Hsrc⟩
      iapply Hk $$ Hown [Hpre Hmid Hpost] Hsh Hsrc
      rw [List.append_assoc]
      have hm1 := (lift_byteSlice_split (GF := GF) bDst 0 pfx (srcBs ++ dstAfter)).mpr
      simp only [Int.zero_add] at hm1
      iapply hm1; isplitl [Hpre]; · iexact Hpre
      iapply (lift_byteSlice_split bDst pfx.length srcBs dstAfter).mpr
      iframe

open Logic.Interface.Libc in
/-- Intra-block `memmove(b + dstOff, b + srcOff, n)` on an owned heap block. -/
theorem wpA_memmove_owned {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {b dlo dhi slo shi sz dstOff srcOff n : Nat} {fullBs : List (Option UInt8)}
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "memmove") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr b dstOff dlo dhi,
        .ptr b srcOff slo shi, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hn63 : n < 2 ^ 63)
    (hdlo : dlo ≤ dstOff) (hdhi : dstOff + n ≤ dhi) (hdsz : dhi ≤ sz)
    (hslo : slo ≤ srcOff) (hshi : srcOff + n ≤ shi) (hssz : shi ≤ sz)
    (hdLen : dstOff + n ≤ fullBs.length) (hsLen : srcOff + n ≤ fullBs.length)
    {env' : AbsEnv}
    (hret : bindRet tysL env dst? (.ptr b dstOff dlo dhi) = some env') :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.ptr b dstOff dlo dhi, .ptr b srcOff slo shi, .int .u64 n]) ∧
      (lift (c99BlockOwned b .libcHeap sz) ∗ lift (c99ByteSlice b 0 fullBs) ∗
        ▷ (lift (c99BlockOwned b .libcHeap sz) -∗
           lift (c99ByteSlice b 0
             (spliceOptBytes fullBs dstOff ((fullBs.drop srcOff).take n))) -∗
           wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  let S := memmoveSummary (c99Logic (extRel ext)) b sz 0 fullBs
    (c99BlockOwned b .libcHeap sz) dstOff srcOff n
  have hdst : ∀ rv h', S.post [.ptr b dstOff dlo dhi, .ptr b srcOff slo shi, .int .u64 n] rv h' →
      ∃ e', bindRet tysL env dst? rv = some e' := by
    intro rv h' hp
    rcases hp with ⟨_, _, _, _, ⟨hhead, _⟩, _⟩
    simp only [List.head?, Option.some.injEq] at hhead; subst hhead
    exact ⟨env', hret⟩
  iintro H
  iapply wpA_call_ext S hnfn
    (hname ▸ hMem.hMemmove b sz 0 fullBs (c99BlockOwned b .libcHeap sz) dstOff srcOff n
      (c99BlockOwned_writable b .libcHeap sz))
    hlen hcast hdst
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Hown, Hbs, Hk⟩⟩
    isplitl [Hown Hbs]
    · dsimp only [S, memmoveSummary, c99Logic]
      iapply (lift_pure_sep _ _).mpr
      isplitr
      · ipureintro
        exact ⟨dlo, dhi, slo, shi, rfl, hn63, Int.le_refl 0, by omega, by omega,
          by simpa using hdlo, by simpa using hdhi, hdsz,
          by simpa using hslo, by simpa using hshi, hssz,
          by simpa using hdLen, by simpa using hsLen⟩
      · iapply (lift_sep _ _).mpr; iframe
    · iintro !> %rv %env'' %hbr Hout
      dsimp only [S, memmoveSummary, c99Logic]
      icases (lift_pure_sep _ _).mp $$ Hout with ⟨%hrv, Hout⟩
      simp only [List.head?, Option.some.injEq] at hrv; subst hrv
      rw [hret] at hbr; obtain rfl := Option.some.inj hbr.symm
      have hnorm : lift (GF := GF) (@Logic.Interface.IProp.sep Heaplet _
          (c99BlockOwned b .libcHeap sz)
          (c99ByteSlice b 0 (spliceOptBytes fullBs ((dstOff : Int) - 0).toNat
            ((fullBs.drop ((srcOff : Int) - 0).toNat).take n)))) ⊢
          iprop(lift (c99BlockOwned b .libcHeap sz) ∗
            lift (c99ByteSlice b 0 (spliceOptBytes fullBs dstOff ((fullBs.drop srcOff).take n)))) := by
        simp only [Int.sub_zero, Int.toNat_natCast]; exact (lift_sep _ _).mp
      icases hnorm $$ Hout with ⟨Hown, Hbs⟩
      iapply Hk $$ Hown Hbs

open Logic.Interface.Libc in
/-- `dst = strlen(src)` on a NUL-terminated byte slice backed by any readable metadata `M`:
preserves both resources and binds `dst` to `str.length`. -/
theorem wpA_strlen_meta {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {bSrc lo hi ssz : Nat} {offSrc : Int} {str : List UInt8} (M : Heaplet → Prop)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99ReadableBlock bSrc ssz h)
    (hname : sym.name = "strlen") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 1 else 1 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr bSrc offSrc lo hi].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hNoNul : str.all (· != 0) = true) (hStr63 : str.length < 2 ^ 63)
    (hoff : 0 ≤ offSrc) (hlo : lo ≤ offSrc.toNat)
    (hhi : offSrc.toNat + str.length + 1 ≤ hi) (hsz : hi ≤ ssz)
    (hdst : castLocal tysL dst (.int .u64 str.length) = some (.int .u64 str.length)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.ptr bSrc offSrc lo hi]) ∧
      (lift M ∗
       lift (c99ByteSlice bSrc offSrc (str.map some ++ [some 0])) ∗
        ▷ (lift M -∗
           lift (c99ByteSlice bSrc offSrc (str.map some ++ [some 0])) -∗
           wpA prog ext K c .skip k tysL (env.update dst (.int .u64 str.length)) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  let P : Heaplet → Prop :=
    @Logic.Interface.IProp.sep Heaplet _ M
      (c99ByteSlice bSrc offSrc (str.map some ++ [some 0]))
  have hP : ∀ h, P h → c99ReadableBlock bSrc ssz h ∧
      (@Logic.Interface.IProp.sep Heaplet _
        (c99ByteSlice bSrc offSrc (str.map some ++ [some 0])) (fun _ => True)) h := by
    rintro _ ⟨h1, h2, hc, rfl, hm, hbs⟩
    exact ⟨c99Readable_mono_left _ _ _ _ hc (hM _ hm),
      ⟨h2, h1, Heaplet.compat_symm _ _ hc, Heaplet.op_comm _ _ hc, hbs, trivial⟩⟩
  let S := strlenSummary (c99Logic (extRel ext)) bSrc ssz offSrc str P
  have hdst' : ∀ rv h', S.post [.ptr bSrc offSrc lo hi] rv h' →
      ∃ e', bindRet tysL env (some dst) rv = some e' := by
    intro rv h' hp
    rcases hp with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩
    exact ⟨env.update dst (.int .u64 str.length), by simp [bindRet, hdst]⟩
  iintro H
  iapply wpA_call_ext S hnfn (hname ▸ hMem.hStrlen bSrc ssz offSrc str P hP) hlen hcast hdst'
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨HM, Hbs, Hk⟩⟩
    isplitl [HM Hbs]
    · dsimp only [S, strlenSummary, c99Logic, P]
      iapply (lift_pure_sep _ _).mpr
      isplitr
      · ipureintro; exact ⟨lo, hi, rfl, hNoNul, hStr63, hoff, hlo, hhi, hsz⟩
      · iapply (lift_sep _ _).mpr; iframe
    · iintro !> %rv %env'' %hbr Hout
      dsimp only [S, strlenSummary, c99Logic, P]
      icases (lift_pure_sep _ _).mp $$ Hout with ⟨%hrv, Hout⟩
      subst hrv
      simp only [bindRet, hdst, Option.map_some, Option.some.injEq] at hbr; subst hbr
      icases (lift_sep _ _).mp $$ Hout with ⟨HM, Hbs⟩
      iapply Hk $$ HM Hbs

open Logic.Interface.Libc in
/-- `dst = strlen(src)` on a shared NUL-terminated byte slice: preserves both resources and binds
`dst` to `str.length`. -/
theorem wpA_strlen {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {bSrc lo hi ssz : Nat} {wSrc : Bool} {offSrc : Int} {str : List UInt8}
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "strlen") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 1 else 1 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr bSrc offSrc lo hi].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hNoNul : str.all (· != 0) = true) (hStr63 : str.length < 2 ^ 63)
    (hoff : 0 ≤ offSrc) (hlo : lo ≤ offSrc.toNat)
    (hhi : offSrc.toNat + str.length + 1 ≤ hi) (hsz : hi ≤ ssz)
    (hdst : castLocal tysL dst (.int .u64 str.length) = some (.int .u64 str.length)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.ptr bSrc offSrc lo hi]) ∧
      (lift (c99SharedBlock bSrc ssz wSrc) ∗
       lift (c99ByteSlice bSrc offSrc (str.map some ++ [some 0])) ∗
        ▷ (lift (c99SharedBlock bSrc ssz wSrc) -∗
           lift (c99ByteSlice bSrc offSrc (str.map some ++ [some 0])) -∗
           wpA prog ext K c .skip k tysL (env.update dst (.int .u64 str.length)) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q :=
  wpA_strlen_meta (c99SharedBlock bSrc ssz wSrc) hMem (c99SharedBlock_readable bSrc ssz wSrc)
    hname hnfn hlen hcast hNoNul hStr63 hoff hlo hhi hsz hdst

/-! ## String literals, no-op `do {} while (0)`, initial globals, and POSIX external rules -/

/-- Any `stackFuel n` entails `lift (fun _ => True)` (useful for `ensures true` entry contracts). -/
theorem stackFuel_entails_lift_true {n : Nat} :
    stackFuel (GF := GF) n ⊢ lift (fun _ => True) :=
  lift_mono fun _ _ => trivial

/-- Any `lift P` entails `lift (fun _ => True)`. -/
theorem lift_entails_lift_true {P : Heaplet → Prop} :
    lift (GF := GF) P ⊢ lift (fun _ => True) :=
  lift_mono fun _ _ => trivial

/-- A global pointer slot guarantees `evalCast (.ptr pt) v = some v` without consuming the slot. -/
theorem lift_globalPointsTo_ptr_cast {tags : TypeEnv} {sym : SymRef} {pt : CTy} {v : AbsVal} :
    lift (GF := GF) (c99GlobalPointsTo tags sym (.ptr pt) (some v)) ⊢
      iprop(⌜Interface.PureEval.evalCast (.ptr pt) v = some v⌝ ∗
        lift (c99GlobalPointsTo tags sym (.ptr pt) (some v))) := by
  unfold lift
  iintro ⟨%h, %hp, Hh⟩
  isplitr
  · ipureintro; exact c99GlobalPointsTo_ptr_cast tags sym pt v h hp
  · iexists h; iframe; ipureintro; exact hp

/-- Split `lift (c99InitialGlobals prog)` into a list of individual `c99GlobalPointsTo` slots
plus the remaining heap. -/
theorem lift_initialGlobals_split (gs : List (SymRef × CTy × Bool))
    (hnodup : (gs.map (·.1)).Nodup)
    (hall : ∀ sym ty needVal, (sym, ty, needVal) ∈ gs →
      0 < sizeofTy prog.tags ty.unqual ∧
      ∃ g ∈ Core.allInitGlobals prog,
        g.sym = sym ∧ g.ty = ty ∧
        (!ty.isConst = true → g.isConst = false) ∧
        (needVal = true → g.initBytes? = none ∧ g.init? = none ∧
          ∃ pt, ty.unqual = .ptr pt)) :
    lift (GF := GF) (c99InitialGlobals prog) ⊢
      lift (gs.foldr
        (fun entry acc =>
          @Logic.Interface.IProp.sep Heaplet _
            (if entry.2.2 then fun h => ∃ v, c99GlobalPointsTo prog.tags entry.1 entry.2.1 (some v) h
             else c99GlobalPointsTo prog.tags entry.1 entry.2.1 none)
            acc)
        (fun h => h = Heaplet.empty)) ∗ lift (fun _ => True) :=
  (lift_mono (c99InitialGlobals_split prog gs hnodup hall)).trans (lift_sep _ _).mp

/-- `do {} while (0);` (`while (1) { if (!0) break; else skip; }`) steps to `skip` in 3 pure steps. -/
theorem wpA_noop_do_while :
    wpA prog ext K c .skip k tysL env blks Q ⊢
      wpA prog ext K c
        (.whileLoop (.intLit .i32 1)
          (.ifElse (.unary .logNot (.intLit .i32 0) (.int .i32)) .breakStmt .skip))
        k tysL env blks Q := by
  iintro H
  iapply wpA_while (av := .int .i32 1) (b := true) rfl
  isplit
  · iapply evalA_pure rfl
  · iintro !>
    simp only [↓reduceIte]
    iapply wpA_if (av := .int .i32 1) (b := true) rfl
    isplit
    · iapply evalA_pure rfl
    · iintro !>
      simp only [↓reduceIte]
      iapply wpA_break_loop
      iintro !>
      iexact H

/-- Zero-step introduction of a program string literal `bs ∈ Core.collectProgStrs prog` as
`lift (c99IsRoCStr (.ptr b 0 0 (bs.length + 1)) bs)`. -/
theorem wpA_intro_strLit {s : Stmt} (bs : List UInt8) (hbs : bs ∈ Core.collectProgStrs prog) :
    iprop(∀ b : Nat, lift (c99IsRoCStr (.ptr b 0 0 (bs.length + 1)) bs) -∗
      wpA prog ext K c s k tysL env blks Q)
    ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA wpC
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_intro_roStr bs hbs
  iintro %b Hro
  iapply H $$ %b [Hro] %loc %addr %tys %sblks %hl %rest %Φ Hk
  unfold lift
  iexists (Heaplet.ofRoStr b bs); iframe; ipureintro; exact ⟨b, rfl, rfl⟩

/-- Evaluating a string literal `.strLit bs` when `lift (c99IsRoCStr (.ptr b 0 0 (bs.length + 1)) bs)`
is in context yields `.ptr b 0 0 (bs.length + 1)`. Non-consuming. -/
theorem evalA_strLit {b : Nat} {bs : List UInt8} :
    lift (GF := GF) (c99IsRoCStr (.ptr b 0 0 (bs.length + 1)) bs) ⊢
      evalA prog env (.strLit bs) (.ptr b 0 0 (bs.length + 1)) := by
  refine reads_lift fun σ hh F hro hop loc addr _ _ => ?_
  rcases hro with ⟨b', hpeq, rfl⟩
  cases hpeq
  have hhas : σ.m.hasRoCStr b bs := hop.2.1.2.2.2.1 b bs (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofRoStr])
  rcases hhas with ⟨hpool, blk, hblk, _, _, hsz, _, _⟩
  refine ⟨.ptr b 0 (Mem.fullSubObj blk), by simp [Eval.evalExpr, hpool, hblk], ?_⟩
  simp [toAbsVal, Mem.fullSubObj, hsz]

/-- `x = "literal"` for `bs ∈ Core.collectProgStrs prog`: introduces the read-only string literal
and binds `x` to its pointer in one step. -/
theorem wpA_setLocal_strLit {x : String} (bs : List UInt8) (hbs : bs ∈ Core.collectProgStrs prog)
    (hc : ∀ b, castLocal tysL x (.ptr b 0 0 (bs.length + 1)) = some (.ptr b 0 0 (bs.length + 1))) :
    iprop(∀ b : Nat, lift (c99IsRoCStr (.ptr b 0 0 (bs.length + 1)) bs) -∗
      ▷ wpA prog ext K c .skip k tysL (env.update x (.ptr b 0 0 (bs.length + 1))) blks Q)
    ⊢ wpA prog ext K c (.setLocal x (.strLit bs)) k tysL env blks Q := by
  iintro H
  iapply wpA_intro_strLit bs hbs
  iintro %b Hro
  iapply wpA_setLocal (av := .ptr b 0 0 (bs.length + 1)) (fun _ _ h => by cases h) (hc b)
  isplit
  · iapply evalA_strLit $$ Hro
  · iapply H $$ %b Hro

open Logic.Interface.Libc in
/-- General `memcpy(dst, src, srcBs.length)` into an arbitrary destination slice `dstBs` at `offDst`
with caller-supplied metadata `M` establishing `WritableBlock` and `ReadableBlock`. -/
theorem wpA_memcpy_slice {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {bDst bSrc dlo dhi slo shi dsz ssz n : Nat} {offDst offSrc : Int}
    {dstBs srcBs : List (Option UInt8)} (M : Heaplet → Prop)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99WritableBlock bDst dsz h ∧ c99ReadableBlock bSrc ssz h)
    (hname : sym.name = "memcpy") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr bDst offDst dlo dhi,
        .ptr bSrc offSrc slo shi, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hn : n = srcBs.length) (hDstGe : n ≤ dstBs.length) (hSrc63 : n < 2 ^ 63)
    (hoffDst : 0 ≤ offDst) (hdlo : dlo ≤ offDst.toNat) (hdhi : offDst.toNat + n ≤ dhi) (hdsz : dhi ≤ dsz)
    (hoffSrc : 0 ≤ offSrc) (hslo : slo ≤ offSrc.toNat) (hshi : offSrc.toNat + n ≤ shi) (hssz : shi ≤ ssz)
    {env' : AbsEnv}
    (hret : bindRet tysL env dst? (.ptr bDst offDst dlo dhi) = some env') :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args
          [.ptr bDst offDst dlo dhi, .ptr bSrc offSrc slo shi, .int .u64 n]) ∧
      (lift M ∗ lift (c99ByteSlice bDst offDst dstBs) ∗ lift (c99ByteSlice bSrc offSrc srcBs) ∗
        ▷ (lift M -∗
           lift (c99ByteSlice bDst offDst (srcBs ++ dstBs.drop n)) -∗
           lift (c99ByteSlice bSrc offSrc srcBs) -∗
           wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  subst hn
  let dstPre := dstBs.take srcBs.length
  let dstSuf := dstBs.drop srcBs.length
  have hSplitD : dstBs = dstPre ++ dstSuf := (List.take_append_drop srcBs.length dstBs).symm
  have hPreLen : dstPre.length = srcBs.length := List.length_take_of_le hDstGe
  let S := memcpySummary (c99Logic (extRel ext)) bDst bSrc dsz ssz offDst offSrc dstPre srcBs M
  have hdst : ∀ rv h', S.post [.ptr bDst offDst dlo dhi, .ptr bSrc offSrc slo shi,
      .int .u64 srcBs.length] rv h' → ∃ e', bindRet tysL env dst? rv = some e' := by
    intro rv h' hp
    rcases hp with ⟨_, _, _, _, ⟨hhead, _⟩, _⟩
    simp only [List.head?, Option.some.injEq] at hhead; subst hhead
    exact ⟨env', hret⟩
  iintro H
  iapply wpA_call_ext S hnfn (hname ▸ hMem.hMemcpy bDst bSrc dsz ssz offDst offSrc dstPre srcBs M hM)
    hlen hcast hdst
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨HM, Hdst, Hsrc, Hk⟩⟩
    ihave Hdst := lift_mono (fun h hh => hSplitD ▸ hh) $$ Hdst
    icases (lift_byteSlice_split bDst offDst dstPre dstSuf).mp $$ Hdst with ⟨Hpre, Hsuf⟩
    isplitl [HM Hpre Hsrc]
    · dsimp only [S, memcpySummary, c99Logic]
      iapply (lift_pure_sep _ _).mpr
      isplitr
      · ipureintro
        exact ⟨dlo, dhi, slo, shi, rfl, hPreLen, hSrc63, hoffDst, hdlo, hdhi, hdsz,
          hoffSrc, hslo, hshi, hssz⟩
      · iapply (lift_sep _ _).mpr
        isplitl [HM]; · iexact HM
        · iapply (lift_sep _ _).mpr; iframe
    · iintro !> %rv %env'' %hbr Hout
      dsimp only [S, memcpySummary, c99Logic]
      icases (lift_pure_sep _ _).mp $$ Hout with ⟨%hrv, Hout⟩
      simp only [List.head?, Option.some.injEq] at hrv; subst hrv
      rw [hret] at hbr; obtain rfl := Option.some.inj hbr.symm
      icases (lift_sep _ _).mp $$ Hout with ⟨HM, HbsOut⟩
      icases (lift_sep _ _).mp $$ HbsOut with ⟨Hpre', Hsrc⟩
      iapply Hk $$ HM [Hpre' Hsuf] Hsrc
      iapply (lift_byteSlice_split bDst offDst srcBs dstSuf).mpr
      rw [← hPreLen]; iframe

open Logic.Interface.Libc in
/-- `memcpy(dst, src, srcBs.length)` into an owned block `bDst` (arbitrary `dstBs` at `offDst`)
from a shared block `bSrc`: handles fresh `malloc` buffers without requiring `pfx ++ restBs`. -/
theorem wpA_memcpy_owned_slice {dst? : Option String} {callee : Expr} {args : List Expr}
    {sym : SymRef} {rty : CTy} {ptys : List CTy} {va : Bool}
    {bDst bSrc dlo dhi slo shi dsz ssz n : Nat} {dom : AllocDomain} {wSrc : Bool}
    {offDst offSrc : Int} {dstBs srcBs : List (Option UInt8)}
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "memcpy") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr bDst offDst dlo dhi,
        .ptr bSrc offSrc slo shi, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hn : n = srcBs.length) (hDstGe : n ≤ dstBs.length) (hSrc63 : n < 2 ^ 63)
    (hoffDst : 0 ≤ offDst) (hdlo : dlo ≤ offDst.toNat) (hdhi : offDst.toNat + n ≤ dhi) (hdsz : dhi ≤ dsz)
    (hoffSrc : 0 ≤ offSrc) (hslo : slo ≤ offSrc.toNat) (hshi : offSrc.toNat + n ≤ shi) (hssz : shi ≤ ssz)
    {env' : AbsEnv}
    (hret : bindRet tysL env dst? (.ptr bDst offDst dlo dhi) = some env') :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args
          [.ptr bDst offDst dlo dhi, .ptr bSrc offSrc slo shi, .int .u64 n]) ∧
      (lift (c99BlockOwned bDst dom dsz) ∗ lift (c99ByteSlice bDst offDst dstBs) ∗
       lift (c99SharedBlock bSrc ssz wSrc) ∗ lift (c99ByteSlice bSrc offSrc srcBs) ∗
        ▷ (lift (c99BlockOwned bDst dom dsz) -∗
           lift (c99ByteSlice bDst offDst (srcBs ++ dstBs.drop n)) -∗
           lift (c99SharedBlock bSrc ssz wSrc) -∗
           lift (c99ByteSlice bSrc offSrc srcBs) -∗
           wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  let M : Heaplet → Prop :=
    @Logic.Interface.IProp.sep Heaplet _ (c99BlockOwned bDst dom dsz) (c99SharedBlock bSrc ssz wSrc)
  have hM : ∀ h, M h → c99WritableBlock bDst dsz h ∧ c99ReadableBlock bSrc ssz h := by
    rintro _ ⟨h1, h2, hc, rfl, ho, hs⟩
    exact ⟨c99Writable_mono_left _ _ _ _ hc (c99BlockOwned_writable _ _ _ _ ho),
      c99Readable_mono_right _ _ _ _ hc (c99SharedBlock_readable _ _ _ _ hs)⟩
  iintro H
  iapply wpA_memcpy_slice M hMem hM hname hnfn hlen hcast hn hDstGe hSrc63
    hoffDst hdlo hdhi hdsz hoffSrc hslo hshi hssz hret
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Hown, Hdst, Hsh, Hsrc, Hk⟩⟩
    isplitl [Hown Hsh]
    · iapply (lift_sep _ _).mpr; iframe
    · isplitl [Hdst]; · iexact Hdst
      isplitl [Hsrc]; · iexact Hsrc
      iintro !> HM Hdst Hsrc
      icases (lift_sep _ _).mp $$ HM with ⟨Hown, Hsh⟩
      iapply Hk $$ Hown Hdst Hsh Hsrc

open Logic.Interface.Libc in
/-- General `memset(dst, c, n)` into an arbitrary destination slice `dstBs` at `offDst` with
caller-supplied metadata `M` establishing `WritableBlock bDst dsz`. -/
theorem wpA_memset_slice {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {bDst dlo dhi dsz n : Nat} {offDst cVal : Int}
    {dstBs : List (Option UInt8)} (M : Heaplet → Prop)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99WritableBlock bDst dsz h)
    (hname : sym.name = "memset") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr bDst offDst dlo dhi,
        .int .i32 cVal, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hDstGe : n ≤ dstBs.length) (hN63 : n < 2 ^ 63)
    (hoffDst : 0 ≤ offDst) (hdlo : dlo ≤ offDst.toNat) (hdhi : offDst.toNat + n ≤ dhi) (hdsz : dhi ≤ dsz)
    {env' : AbsEnv}
    (hret : bindRet tysL env dst? (.ptr bDst offDst dlo dhi) = some env') :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args
          [.ptr bDst offDst dlo dhi, .int .i32 cVal, .int .u64 n]) ∧
      (lift M ∗ lift (c99ByteSlice bDst offDst dstBs) ∗
        ▷ (lift M -∗
           lift (c99ByteSlice bDst offDst
             (List.replicate n (some (UInt8.ofNat ((BitVec.ofInt 32 cVal).toNat % 256))) ++
               dstBs.drop n)) -∗
           wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  let dstPre := dstBs.take n
  let dstSuf := dstBs.drop n
  have hSplitD : dstBs = dstPre ++ dstSuf := (List.take_append_drop n dstBs).symm
  have hPreLen : dstPre.length = n := List.length_take_of_le hDstGe
  let S := memsetSummary (c99Logic (extRel ext)) bDst dsz offDst dstPre M
  have hdst : ∀ rv h', S.post [.ptr bDst offDst dlo dhi, .int .i32 cVal, .int .u64 n] rv h' →
      ∃ e', bindRet tysL env dst? rv = some e' := by
    intro rv h' hp
    rcases hp with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩
    exact ⟨env', hret⟩
  iintro H
  iapply wpA_call_ext S hnfn (hname ▸ hMem.hMemset bDst dsz offDst dstPre M hM) hlen hcast hdst
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨HM, Hdst, Hk⟩⟩
    ihave Hdst := lift_mono (fun h hh => hSplitD ▸ hh) $$ Hdst
    icases (lift_byteSlice_split bDst offDst dstPre dstSuf).mp $$ Hdst with ⟨Hpre, Hsuf⟩
    isplitl [HM Hpre]
    · dsimp only [S, memsetSummary, c99Logic]
      iapply (lift_pure_sep _ _).mpr
      isplitr
      · ipureintro
        exact ⟨dlo, dhi, cVal, by rw [hPreLen], by omega, hoffDst, hdlo, by omega, hdsz⟩
      · iapply (lift_sep _ _).mpr; iframe
    · iintro !> %rv %env'' %hbr Hout
      dsimp only [S, memsetSummary, c99Logic]
      icases (lift_pure_sep _ _).mp $$ Hout with ⟨%hrv, Hout⟩
      subst hrv
      rw [hret] at hbr; obtain rfl := Option.some.inj hbr.symm
      icases (lift_sep _ _).mp $$ Hout with ⟨HM, Hpre'⟩
      iapply Hk $$ HM [Hpre' Hsuf]
      have hgoal : List.replicate n (some (UInt8.ofNat ((BitVec.ofInt 32 cVal).toNat % 256))) ++
          dstBs.drop n =
          List.replicate dstPre.length (some (UInt8.ofNat ((BitVec.ofInt 32 cVal).toNat % 256))) ++
          dstSuf := by rw [hPreLen]
      rw [hgoal]
      iapply (lift_byteSlice_split bDst offDst _ dstSuf).mpr
      rw [List.length_replicate]; iframe

open Logic.Interface.Libc in
/-- `memset(dst, 0, n)` specialization with simplified byte value `some 0`. -/
theorem wpA_memset_zero_slice {dst? : Option String} {callee : Expr} {args : List Expr}
    {sym : SymRef} {rty : CTy} {ptys : List CTy} {va : Bool}
    {bDst dlo dhi dsz n : Nat} {offDst : Int}
    {dstBs : List (Option UInt8)} (M : Heaplet → Prop)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99WritableBlock bDst dsz h)
    (hname : sym.name = "memset") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr bDst offDst dlo dhi,
        .int .i32 0, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hDstGe : n ≤ dstBs.length) (hN63 : n < 2 ^ 63)
    (hoffDst : 0 ≤ offDst) (hdlo : dlo ≤ offDst.toNat) (hdhi : offDst.toNat + n ≤ dhi) (hdsz : dhi ≤ dsz)
    {env' : AbsEnv}
    (hret : bindRet tysL env dst? (.ptr bDst offDst dlo dhi) = some env') :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args
          [.ptr bDst offDst dlo dhi, .int .i32 0, .int .u64 n]) ∧
      (lift M ∗ lift (c99ByteSlice bDst offDst dstBs) ∗
        ▷ (lift M -∗
           lift (c99ByteSlice bDst offDst (List.replicate n (some 0) ++ dstBs.drop n)) -∗
           wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q :=
  wpA_memset_slice M hMem hM hname hnfn hlen hcast hDstGe hN63 hoffDst hdlo hdhi hdsz hret

open Logic.Interface.Libc in
/-- `dst = fcntl(fd, F_GETFD)` (`F_GETFD = 1`): consumes no heap resources and binds `dst` to
an `i32` result `r` satisfying `r = -1 ∨ (0 ≤ r ∧ r ≤ IntKind.i32.maxVal)`. -/
theorem wpA_fcntl_getfd {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fd : Int}
    (hFcntl : c99ExtValid (extRel ext) "fcntl" (fcntlGetfdSummary (c99Logic (extRel ext))))
    (hname : sym.name = "fcntl") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.int .i32 fd, .int .i32 1].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hdst : ∀ r : Int, r = -1 ∨ (0 ≤ r ∧ r ≤ IntKind.i32.maxVal) →
      castLocal tysL dst (.int .i32 r) = some (.int .i32 r)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.int .i32 fd, .int .i32 1]) ∧
      ▷ (∀ r : Int, ⌜r = -1 ∨ (0 ≤ r ∧ r ≤ IntKind.i32.maxVal)⌝ -∗
        wpA prog ext K c .skip k tysL (env.update dst (.int .i32 r)) blks Q))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  let S := fcntlGetfdSummary (c99Logic (extRel ext))
  have hdst' : ∀ rv h', S.post [.int .i32 fd, .int .i32 1] rv h' →
      ∃ e', bindRet tysL env (some dst) rv = some e' := by
    intro rv h' hp
    rcases hp with ⟨⟨r, rfl, hr⟩, _⟩
    exact ⟨env.update dst (.int .i32 r), by simp [bindRet, hdst r hr]⟩
  iintro H
  iapply wpA_call_ext_emp S hnfn (hname ▸ hFcntl) hlen hcast hdst' ⟨⟨fd, rfl⟩, rfl⟩
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, Hk⟩
    iintro !> %rv %env' %hbr Hout
    icases (lift_pure (P := S.post [.int .i32 fd, .int .i32 1] rv)
      (φ := ∃ r : Int, rv = .int .i32 r ∧ (r = -1 ∨ (0 ≤ r ∧ r ≤ IntKind.i32.maxVal)))
      (fun _ hp => hp.1)) $$ Hout with %hr
    rcases hr with ⟨r, rfl, hr⟩
    simp only [bindRet, hdst r hr, Option.map_some, Option.some.injEq] at hbr; subst hbr
    iapply Hk $$ %r %hr

open Logic.Interface.Libc in
/-- `dst = open(path, flags)` on a static `.rodata` string literal: preserves `c99IsRoCStr p bs`
and binds `dst` to an `i32` fd within `[INT_MIN, INT_MAX]`. -/
theorem wpA_open_cstr {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {p : AbsVal} {flags : Int} {bs : List UInt8}
    (hOpen : c99ExtValid (extRel ext) "open" (openRoCStrSummary (c99Logic (extRel ext))))
    (hname : sym.name = "open") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([p, .int .i32 flags].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hNoCreat : ((BitVec.ofInt 32 flags).toNat &&& 0x40) = 0)
    (hNoTmp : ((BitVec.ofInt 32 flags).toNat &&& 0x410000) ≠ 0x410000)
    (hdst : ∀ fd : Int, IntKind.i32.minVal ≤ fd → fd ≤ IntKind.i32.maxVal →
      castLocal tysL dst (.int .i32 fd) = some (.int .i32 fd)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [p, .int .i32 flags]) ∧
      (lift (c99IsRoCStr p bs) ∗
        ▷ (∀ (fd : Int) (bs' : List UInt8), ⌜IntKind.i32.minVal ≤ fd ∧ fd ≤ IntKind.i32.maxVal⌝ -∗
          lift (c99IsRoCStr p bs') -∗
          wpA prog ext K c .skip k tysL (env.update dst (.int .i32 fd)) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  let S := openRoCStrSummary (c99Logic (extRel ext))
  have hdst' : ∀ rv h', S.post [p, .int .i32 flags] rv h' →
      ∃ e', bindRet tysL env (some dst) rv = some e' := by
    intro rv h' hp
    rcases hp with ⟨⟨fd, rfl, hlo, hhi⟩, _⟩
    exact ⟨env.update dst (.int .i32 fd), by simp [bindRet, hdst fd hlo hhi]⟩
  iintro H
  iapply wpA_call_ext S hnfn (hname ▸ hOpen) hlen hcast hdst'
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Hro, Hk⟩⟩
    isplitl [Hro]
    · iapply lift_mono (fun h hro => ⟨p, flags, bs, rfl, hNoCreat, hNoTmp, hro⟩) $$ Hro
    · iintro !> %rv %env' %hbr Hout
      dsimp only [S, openRoCStrSummary, c99Logic]
      icases (lift_and_pure _ _).mp $$ Hout with ⟨%hfd, Hro'⟩
      rcases hfd with ⟨fd, rfl, hlo, hhi⟩
      simp only [bindRet, hdst fd hlo hhi, Option.map_some, Option.some.injEq] at hbr; subst hbr
      have hex : lift (GF := GF) (fun h => ∃ p' flags' bs',
            [p, AbsVal.int .i32 flags] = [p', .int .i32 flags'] ∧ c99IsRoCStr p' bs' h) ⊢
          iprop(∃ bs' : List UInt8, lift (c99IsRoCStr p bs')) := by
        iintro Hx
        icases (lift_exists _).mp $$ Hx with ⟨%p', Hx⟩
        icases (lift_exists _).mp $$ Hx with ⟨%flags', Hx⟩
        icases (lift_exists _).mp $$ Hx with ⟨%bs', Hx⟩
        icases (lift_and_pure _ _).mp $$ Hx with ⟨%heq, Hx⟩
        simp only [List.cons.injEq, and_true] at heq
        rcases heq with ⟨rfl, _⟩
        iexists bs'; iexact Hx
      icases hex $$ Hro' with ⟨%bs', Hro'⟩
      iapply Hk $$ %fd %bs' %(⟨hlo, hhi⟩) Hro'

open Logic.Interface.Libc in
/-- `dst = signal(signum, SIG_IGN)`: consumes no heap resources and binds `dst` to either `NULL`
or a `void (*)(int)` function pointer. -/
theorem wpA_signal_ign {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {signum : Int} {sig : CTy}
    (hSignal : c99ExtValid (extRel ext) "signal" (signalIgnSummary (c99Logic (extRel ext))))
    (hname : sym.name = "signal") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hsig : sig.unqual = .fnPtr .void [.int .i32] false)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip
        ([AbsVal.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hdst : ∀ rv, (rv = .null ∨ ∃ s sig', rv = .fnPtr s sig' ∧
        sig'.unqual = .fnPtr .void [.int .i32] false) →
      castLocal tysL dst rv = some rv) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig]) ∧
      ▷ (∀ rv : AbsVal, wpA prog ext K c .skip k tysL (env.update dst rv) blks Q))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  let S := signalIgnSummary (c99Logic (extRel ext))
  have hdst' : ∀ rv h', S.post [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] rv h' →
      ∃ e', bindRet tysL env (some dst) rv = some e' := fun rv _ hp =>
    ⟨env.update dst rv, by simp [bindRet, hdst rv hp.1]⟩
  iintro H
  iapply wpA_call_ext_emp S hnfn (hname ▸ hSignal) hlen hcast hdst' ⟨⟨signum, sig, rfl, hsig⟩, rfl⟩
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, Hk⟩
    iintro !> %rv %env' %hbr Hout
    icases (lift_pure (P := S.post [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] rv)
      (φ := rv = .null ∨ ∃ s sig', rv = .fnPtr s sig' ∧
        sig'.unqual = .fnPtr .void [.int .i32] false)
      (fun _ hp => hp.1)) $$ Hout with %hrv
    simp only [bindRet, hdst rv hrv, Option.map_some, Option.some.injEq] at hbr; subst hbr
    iapply Hk $$ %rv

/-! ## Byte pointer arithmetic (`const`-qualified), pointer equality, byte-slice loads,
read-only `const` global byte loads, general `evalA` returns, and `strcmp` -/

private theorem sizeofTy_unqual (tags : TypeEnv) : ∀ ty : CTy, sizeofTy tags ty.unqual = sizeofTy tags ty
  | .const_ t => sizeofTy_unqual tags t
  | .void | .bool | .int _ | .flt _ | .ptr _ | .fnPtr _ _ _ | .array _ _ | .structTy _ | .unionTy _ => rfl

private theorem sizeofTy_byte_of_unqual {tags : TypeEnv} {elemTy : CTy}
    (hek : elemTy.unqual = .int .i8 ∨ elemTy.unqual = .int .u8) :
    sizeofTy tags elemTy = 1 := by
  rw [← sizeofTy_unqual tags elemTy]
  rcases hek with h | h <;> rw [h] <;> rfl

/-- Byte pointer addition `base + idx` allowing `const`-qualified byte element types. -/
theorem evalA_ptrAdd_byte_ty {base idx : Expr} {elemTy : CTy} {b : Nat} {off iv : Int} {lo hi : Nat}
    {k : IntKind}
    (hek : elemTy.unqual = .int .i8 ∨ elemTy.unqual = .int .u8)
    (h0 : 0 ≤ off + iv) (h63 : off + iv < 2 ^ 63)
    (hlo : lo ≤ (off + iv).toNat) (hhi : (off + iv).toNat ≤ hi) :
    iprop((evalA (GF := GF) prog env base (.ptr b off lo hi) ∧
        evalA prog env idx (.int k iv)) ∧ Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.ptrAdd base elemTy idx) (.ptr b (off + iv) lo hi) := by
  have hadd : Interface.PureEval.evalPtrAdd prog.tags (.ptr b off lo hi) elemTy iv =
      some (.ptr b (off + iv) lo hi) := by
    have hsz : sizeofTy prog.tags elemTy = 1 := sizeofTy_byte_of_unqual hek
    simp only [Interface.PureEval.evalPtrAdd, hsz]
    by_cases hiz : iv = 0
    · subst hiz
      simp only [Int.add_zero] at h0 h63 hlo hhi ⊢
      simp [h0, hlo, hhi]
      omega
    · have hmax : max (1 : Int) (1 : Int) = 1 := by decide
      simp [hmax, h0, hlo, hhi]
      omega
  exact evalA_ptrAdd hadd

private theorem decodeByte_i8 (byte : UInt8) :
    ∃ sv, decodeVal (.int .i8) [.byte byte] = some sv ∧
      toAbsVal sv = some (.int .i8 (Logic.Interface.u8ToI8 byte)) := by
  refine ⟨.int .i8 byte.toBitVec, ?_, ?_⟩
  · simp [decodeVal, CTy.unqual, Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits,
      Nat.shiftLeft_zero, guard]; rfl
  · simp only [toAbsVal, IntKind.signed, ↓reduceIte, Option.some.injEq, AbsVal.int.injEq, _root_.true_and]
    unfold Logic.Interface.u8ToI8
    have hlt : byte.toNat < 256 := byte.toBitVec.isLt
    change byte.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]
    have htn : byte.toBitVec.toNat = byte.toNat := rfl
    rw [htn]
    split <;> split <;> omega

private theorem decodeByte_u8 (byte : UInt8) :
    ∃ sv, decodeVal (.int .u8) [.byte byte] = some sv ∧
      toAbsVal sv = some (.int .u8 (byte.toNat : Int)) := by
  refine ⟨.int .u8 byte.toBitVec, ?_, ?_⟩
  · simp [decodeVal, CTy.unqual, Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits,
      Nat.shiftLeft_zero, guard]; rfl
  · simp only [toAbsVal, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      AbsVal.int.injEq, _root_.true_and]
    rfl

private theorem readTyped_byte_of_blk {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {so : Int64} {sub : SubObj} {ty : CTy} {ik : IntKind} {byte : UInt8}
    (hty : ty.unqual = .int ik) (hik : ik = .i8 ∨ ik = .u8)
    (hblk : m.blocks b = some blk) (hbyte : blk.bytes so.toInt.toNat = .byte byte)
    (h0 : 0 ≤ so.toInt) (hlo : sub.lo ≤ so.toInt.toNat)
    (hhi : so.toInt.toNat + 1 ≤ sub.hi) (hsz : sub.hi ≤ blk.size) :
    ∃ sv, m.readTyped tags b so sub ty = some sv ∧
      toAbsVal sv = some (.int ik (if ik = .i8 then Logic.Interface.u8ToI8 byte else (byte.toNat : Int))) := by
  have hsz1 : sizeofTy tags ty.unqual = 1 := by
    rw [hty]; rcases hik with rfl | rfl <;> rfl
  have hal1 : alignofTy tags ty.unqual = 1 := by
    rw [hty]; rcases hik with rfl | rfl <;> rfl
  have hal : Mem.isAligned blk so (alignofTy tags ty.unqual) = true := by
    rw [hal1]; simp [Mem.isAligned, h0, Nat.mod_one]
  have hsub : Mem.inSubBounds blk sub so 1 = true := by
    simp only [Mem.inSubBounds, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, hlo, hhi, hsz⟩
  have hrd : m.readBytes b so sub (sizeofTy tags ty.unqual) = some [.byte byte] := by
    rw [hsz1]
    have hr : List.range 1 = [0] := rfl
    simp only [Mem.readBytes, hblk, hsub, bind, Option.bind, guard, Pure.pure, ↓reduceIte, hr,
      List.map, Nat.add_zero, hbyte]
  rcases hik with rfl | rfl
  · obtain ⟨sv, hdec, hto⟩ := decodeByte_i8 byte
    have hdec' : decodeVal ty [.byte byte] = some sv := by
      unfold decodeVal at hdec ⊢; rw [hty]; exact hdec
    exact ⟨sv, readTyped_of_decode hblk (by omega) hal hrd hdec', by simpa using hto⟩
  · obtain ⟨sv, hdec, hto⟩ := decodeByte_u8 byte
    have hdec' : decodeVal ty [.byte byte] = some sv := by
      unfold decodeVal at hdec ⊢; rw [hty]; exact hdec
    exact ⟨sv, readTyped_of_decode hblk (by omega) hal hrd hdec', by simpa using hto⟩

/-- Non-consuming single-byte load (`i8`/`u8`) at index `rel` inside `c99ByteSlice b baseOff fullBs`. -/
theorem wpA_load_byte_in_slice {dst : String} {addr : Expr} {ty : CTy} {ik : IntKind}
    {b : Nat} {baseOff : Int} {rel lo hi : Nat} {fullBs : List (Option UInt8)}
    {byte : UInt8} {v' : AbsVal}
    (hty : ty.unqual = .int ik) (hik : ik = .i8 ∨ ik = .u8)
    (hbase : 0 ≤ baseOff) (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hbyte : fullBs[rel]? = some (some byte))
    (hc : castLocal tysL dst
      (.int ik (if ik = .i8 then Logic.Interface.u8ToI8 byte else (byte.toNat : Int))) = some v') :
    iprop(((evalA prog env addr (.ptr b (baseOff + rel) lo hi) ∧
        Reads (LiveAt (prog := prog) b hi)) ∧
        lift (c99ByteSlice b baseOff fullBs)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  let φ : CState prog → Prop := fun σ =>
    (∀ loc addr', EnvAgree env loc → AddrEnvAgree env addr' →
      ∃ sv, Eval.evalExpr prog loc addr' σ.g σ.m addr = some sv ∧
        toAbsVal sv = some (.ptr b (baseOff + rel) lo hi)) ∧
    LiveAt b hi σ ∧
    ∃ blk, σ.m.blocks b = some blk ∧ baseOff.toNat + rel < blk.size ∧
      blk.bytes (baseOff.toNat + rel) = .byte byte
  have hrelLt : rel < fullBs.length := by
    by_cases hlt : rel < fullBs.length
    · exact hlt
    · rw [List.getElem?_eq_none (by omega)] at hbyte; cases hbyte
  have hsliceReads : lift (GF := GF) (c99ByteSlice b baseOff fullBs) ⊢
      Reads (prog := prog) (fun σ => ∃ blk, σ.m.blocks b = some blk ∧
        baseOff.toNat + rel < blk.size ∧ blk.bytes (baseOff.toNat + rel) = .byte byte) := by
    refine reads_lift fun σ hh F hSl hop => ?_
    rcases hSl with ⟨_, raw, ⟨hlen, hmatch⟩, rfl⟩
    have hm := hmatch rel hrelLt
    rw [List.getElem?_eq_getElem hrelLt, Option.some.injEq] at hbyte
    rw [hbyte] at hm
    have hrelRaw : rel < raw.length := by omega
    have hget : (Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat raw) F).bytes
        (b, baseOff.toNat + rel) = some (.byte byte) := by
      have hsub : baseOff.toNat + rel - baseOff.toNat = rel := Nat.add_sub_cancel_left _ _
      simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofBytesOnly, beq_self_eq_true,
        Nat.le_add_right, true_and, hsub, hm]
      have hlt : baseOff.toNat + rel < baseOff.toNat + raw.length := by omega
      simp [hlt]
    exact hop.2.1.2.1 b (baseOff.toNat + rel) (.byte byte) hget
  refine .trans (and_mono_left ((and_mono reads_and hsliceReads).trans reads_and))
    (wpA_read (fun σ =>
      ((∀ loc addr', EnvAgree env loc → AddrEnvAgree env addr' →
        ∃ sv, Eval.evalExpr prog loc addr' σ.g σ.m addr = some sv ∧
          toAbsVal sv = some (.ptr b (baseOff + rel) lo hi)) ∧
        LiveAt b hi σ) ∧
      ∃ blk, σ.m.blocks b = some blk ∧ baseOff.toNat + rel < blk.size ∧
        blk.bytes (baseOff.toNat + rel) = .byte byte)
      (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update dst v') ?_ |> fun h =>
        .trans (and_mono_right ?_) h)
  · intro o σ ⟨⟨heA, ⟨blkL, hblkL, hhiSz⟩⟩, ⟨blkB, hblkB, _, hby⟩⟩ loc addr' tys sblks hl K' rest
    rw [hblkL] at hblkB; cases hblkB
    obtain ⟨svA, hevA, htoA⟩ := heA loc addr' hl.vals hl.addrs
    obtain ⟨so, sub, rfl, hso, rfl, rfl⟩ := toAbsVal_ptr htoA
    have hsoNat : so.toInt.toNat = baseOff.toNat + rel := by omega
    obtain ⟨sv, hrd, htoSv⟩ := readTyped_byte_of_blk hty hik hblkL
      (by rw [hsoNat]; exact hby) (by omega) (by omega) (by omega) hhiSz
    obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys htoSv hc
    exact ⟨.skip, k, loc.insert dst sv', env.update dst v',
      stepStmt_load_ok hevA hrd hset,
      ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩, rfl, rfl, rfl⟩
  · iintro H !> %s' %k' %env' %hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    iexact H

/-- Non-consuming single-byte `i8` load at index `rel` inside `c99ByteSlice b baseOff fullBs`. -/
theorem wpA_load_i8_in_slice {dst : String} {addr : Expr} {ty : CTy}
    {b : Nat} {baseOff : Int} {rel lo hi : Nat} {fullBs : List (Option UInt8)}
    {byte : UInt8} {v' : AbsVal}
    (hty : ty.unqual = .int .i8)
    (hbase : 0 ≤ baseOff) (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hbyte : fullBs[rel]? = some (some byte))
    (hc : castLocal tysL dst (.int .i8 (Logic.Interface.u8ToI8 byte)) = some v') :
    iprop(((evalA prog env addr (.ptr b (baseOff + rel) lo hi) ∧
        Reads (LiveAt (prog := prog) b hi)) ∧
        lift (c99ByteSlice b baseOff fullBs)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q :=
  wpA_load_byte_in_slice hty (Or.inl rfl) hbase hlo hhi hbyte hc

/-- Non-consuming single-byte `u8` load at index `rel` inside `c99ByteSlice b baseOff fullBs`. -/
theorem wpA_load_u8_in_slice {dst : String} {addr : Expr} {ty : CTy}
    {b : Nat} {baseOff : Int} {rel lo hi : Nat} {fullBs : List (Option UInt8)}
    {byte : UInt8} {v' : AbsVal}
    (hty : ty.unqual = .int .u8)
    (hbase : 0 ≤ baseOff) (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hbyte : fullBs[rel]? = some (some byte))
    (hc : castLocal tysL dst (.int .u8 (byte.toNat : Int)) = some v') :
    iprop(((evalA prog env addr (.ptr b (baseOff + rel) lo hi) ∧
        Reads (LiveAt (prog := prog) b hi)) ∧
        lift (c99ByteSlice b baseOff fullBs)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q :=
  wpA_load_byte_in_slice hty (Or.inr rfl) hbase hlo hhi hbyte hc

/-- Read-only `const` global byte array load (`dst = tbl[idx]`): requires ZERO Iris hypotheses! -/
theorem wpA_load_ro_global_byte {dst : String} {sym : SymRef} {addrTy elemTy ty : CTy} {idx : Expr}
    {ik rk : IntKind} {g : GlobalDef} {ubs : List UInt8} {iv : Int} {i : Nat} {v' : AbsVal}
    (hg : g ∈ prog.globals) (hsym : g.sym = sym) (hgc : g.isConst = true) (hgtc : g.ty.isConst = false)
    (hubs : evalPureConstBytes prog.tags g = some ubs)
    (hek : elemTy.unqual = .int .i8 ∨ elemTy.unqual = .int .u8)
    (hty : ty.unqual = .int ik) (hik : ik = .i8 ∨ ik = .u8)
    (hidx : Interface.PureEval.evalExpr env idx = some (.int rk iv))
    (hiEq : iv = (i : Int)) (hlt : i < ubs.length)
    (hc : castLocal tysL dst
      (.int ik (if ik = .i8 then Logic.Interface.u8ToI8 (ubs.getD i 0) else ((ubs.getD i 0).toNat : Int))) =
      some v') :
    iprop(▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst (.ptrAdd (.addrOfGlobal sym addrTy) elemTy idx) ty) k tysL env blks Q := by
  have hgetD : ubs.getD i 0 = ubs[i]'hlt := by simp [List.getD, hlt]
  let φ : CState prog → Prop := fun σ =>
    ∃ (b : BlockId) (gty : CTy) (blk : Block),
      σ.g[g.sym]? = some (b, gty) ∧ σ.m.blocks b = some blk ∧
      blk.size = max 1 (sizeofTy prog.tags g.ty) ∧ blk.perm = .ro ∧
      blk.baseAddr % max 1 (alignofTy prog.tags g.ty) = 0 ∧
      ubs.length ≤ blk.size ∧
      ∀ j (hj : j < ubs.length), blk.bytes j = .byte (ubs[j]'hj)
  have hReads : ⊢ Reads (GF := GF) (prog := prog) φ := by
    unfold Reads
    iintro %σ Hσ
    iapply stInterp_roGlobal hg hgc hgtc hubs σ $$ Hσ
  refine .trans (and_intro (by iintro _; iapply hReads) ?_)
    (wpA_read φ (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update dst v') ?_)
  · iintro H !> %s' %k' %env' %hp
    obtain ⟨rfl, rfl, rfl⟩ := hp; iexact H
  · intro o σ ⟨b, gty, blk, hgl, hblk, _, _, _, hlenSz, hbytes⟩ loc addr' tys sblks hl K' rest
    subst hsym; subst hiEq
    obtain ⟨svI, hevI, htoI⟩ := pureEval_sound (prog := prog) (addrLocals := addr') (globals := σ.g)
      (m := σ.m) hl.vals hidx
    have hasI : Eval.valAsInt? svI = some (rk, (i : Int)) := asInt_sound htoI rfl
    have hlt63 : i < 2 ^ 63 := by
      have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
    have hsz1 : sizeofTy prog.tags elemTy = 1 := sizeofTy_byte_of_unqual hek
    have hiToInt : (Int64.ofInt (i : Int)).toInt = (i : Int) := Heaplet.int64_ofInt_nat hlt63
    have haddr : Eval.evalExpr prog loc addr' σ.g σ.m (.ptrAdd (.addrOfGlobal g.sym addrTy) elemTy idx) =
        some (.ptr b (Int64.ofInt (i : Int)) (Mem.fullSubObj blk)) := by
      simp only [Eval.evalExpr, hgl, hblk, bind, Option.bind, Pure.pure, hevI, hasI]
      unfold Eval.evalPtrAdd Eval.evalPtrAddWith
      rw [hsz1]
      have hz : (0 : Int64).toInt = 0 := rfl
      by_cases hi0 : i = 0
      · subst hi0
        simp [hblk, Mem.fullSubObj, hz]
      · have hiz : ((i : Int) == 0) = false := beq_false_of_ne (by omega)
        have hmax : max (1 : Int) (1 : Int) = 1 := by decide
        simp [hiz, hblk, hz, hmax, Mem.fullSubObj, show i ≤ blk.size by omega, guard]
    obtain ⟨sv, hrd, htoSv⟩ := readTyped_byte_of_blk (so := Int64.ofInt (i : Int))
      (sub := Mem.fullSubObj blk) (byte := ubs.getD i 0) hty hik hblk
      (by rw [hiToInt, Int.toNat_natCast, hgetD]; exact hbytes i hlt)
      (by omega) (by simp [Mem.fullSubObj]) (by simp [Mem.fullSubObj, hiToInt]; omega)
      (by simp [Mem.fullSubObj])
    obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys htoSv hc
    exact ⟨.skip, k, loc.insert dst sv', env.update dst v',
      stepStmt_load_ok haddr hrd hset,
      ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩, rfl, rfl, rfl⟩

/-- Read-only `const` global `u8` array load (`dst = tbl[idx]`). -/
theorem wpA_load_ro_global_u8 {dst : String} {sym : SymRef} {addrTy elemTy ty : CTy} {idx : Expr}
    {rk : IntKind} {g : GlobalDef} {ubs : List UInt8} {iv : Int} {i : Nat} {v' : AbsVal}
    (hg : g ∈ prog.globals) (hsym : g.sym = sym) (hgc : g.isConst = true) (hgtc : g.ty.isConst = false)
    (hubs : evalPureConstBytes prog.tags g = some ubs)
    (hek : elemTy.unqual = .int .i8 ∨ elemTy.unqual = .int .u8)
    (hty : ty.unqual = .int .u8)
    (hidx : Interface.PureEval.evalExpr env idx = some (.int rk iv))
    (hiEq : iv = (i : Int)) (hlt : i < ubs.length)
    (hc : castLocal tysL dst (.int .u8 ((ubs.getD i 0).toNat : Int)) = some v') :
    iprop(▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst (.ptrAdd (.addrOfGlobal sym addrTy) elemTy idx) ty) k tysL env blks Q :=
  wpA_load_ro_global_byte hg hsym hgc hgtc hubs hek hty (Or.inr rfl) hidx hiEq hlt hc

/-- Read-only `const` global `i8` array load (`dst = tbl[idx]`). -/
theorem wpA_load_ro_global_i8 {dst : String} {sym : SymRef} {addrTy elemTy ty : CTy} {idx : Expr}
    {rk : IntKind} {g : GlobalDef} {ubs : List UInt8} {iv : Int} {i : Nat} {v' : AbsVal}
    (hg : g ∈ prog.globals) (hsym : g.sym = sym) (hgc : g.isConst = true) (hgtc : g.ty.isConst = false)
    (hubs : evalPureConstBytes prog.tags g = some ubs)
    (hek : elemTy.unqual = .int .i8 ∨ elemTy.unqual = .int .u8)
    (hty : ty.unqual = .int .i8)
    (hidx : Interface.PureEval.evalExpr env idx = some (.int rk iv))
    (hiEq : iv = (i : Int)) (hlt : i < ubs.length)
    (hc : castLocal tysL dst (.int .i8 (Logic.Interface.u8ToI8 (ubs.getD i 0))) = some v') :
    iprop(▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst (.ptrAdd (.addrOfGlobal sym addrTy) elemTy idx) ty) k tysL env blks Q :=
  wpA_load_ro_global_byte hg hsym hgc hgtc hubs hek hty (Or.inl rfl) hidx hiEq hlt hc

/-- Pointer equality/inequality (`==` / `!=`) between two live in-bounds pointers (`o1 < hi1`,
`o2 < hi2`, ruling out one-past-the-end aliasing). -/
theorem evalA_ptrCmp_ptrs {op : BinOp} {l r : Expr} {ty : CTy}
    {b1 b2 lo1 hi1 lo2 hi2 : Nat} {o1 o2 : Int}
    (hop : op = .eq ∨ op = .ne) (ho1 : o1 < (hi1 : Int)) (ho2 : o2 < (hi2 : Int)) :
    iprop(((evalA (GF := GF) prog env l (.ptr b1 o1 lo1 hi1) ∧
        evalA prog env r (.ptr b2 o2 lo2 hi2)) ∧
        Reads (LiveAt (prog := prog) b1 hi1)) ∧
        Reads (LiveAt (prog := prog) b2 hi2))
    ⊢ evalA prog env (.binary op l r ty)
        (.int .i32 (if (if op = .eq then (b1 = b2 ∧ o1 = o2) else ¬(b1 = b2 ∧ o1 = o2)) then 1 else 0)) := by
  refine ((and_mono_left ((and_mono_left reads_and).trans reads_and)).trans reads_and).trans
    (reads_mono fun σ ⟨⟨⟨hl, hr⟩, ⟨blk1, hblk1, hsz1⟩⟩, ⟨blk2, hblk2, hsz2⟩⟩ loc addr hag haddr => ?_)
  obtain ⟨sv1, hev1, hto1⟩ := hl loc addr hag haddr
  obtain ⟨sv2, hev2, hto2⟩ := hr loc addr hag haddr
  obtain ⟨so1, sub1, rfl, hso1, _, _⟩ := toAbsVal_ptr hto1
  obtain ⟨so2, sub2, rfl, hso2, _, _⟩ := toAbsVal_ptr hto2
  have h1 : (so1.toInt == (blk1.size : Int)) = false := beq_false_of_ne (by omega)
  have h2 : (so2.toInt == (blk2.size : Int)) = false := beq_false_of_ne (by omega)
  have hsoEq : (so1 == so2) = decide (o1 = o2) := by
    by_cases h : o1 = o2
    · have : so1 = so2 := by
        have ht : so1.toInt = so2.toInt := by omega
        exact Int64.toBitVec_inj.mp (BitVec.eq_of_toInt_eq ht)
      simp [h, this]
    · have : so1 ≠ so2 := fun heq => h (by rw [← hso1, ← hso2, heq])
      simp [h, beq_false_of_ne this]
  rcases hop with rfl | rfl
  · simp only [↓reduceIte]
    refine ⟨.int .i32 (if (b1 = b2 ∧ o1 = o2) then 1 else 0), ?_, by split <;> decide⟩
    simp only [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk1, hblk2, Option.map_some,
      bind, Option.bind, h1, h2, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : b1 = b2
    · subst hb; simp only [beq_self_eq_true, ↓reduceIte, hsoEq, _root_.true_and]; by_cases ho : o1 = o2 <;> simp [ho]
    · simp [beq_false_of_ne hb, hb]
  · have hne : (BinOp.ne = BinOp.eq) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨.int .i32 (if ¬(b1 = b2 ∧ o1 = o2) then 1 else 0), ?_, by split <;> decide⟩
    simp only [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk1, hblk2, Option.map_some,
      bind, Option.bind, h1, h2, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : b1 = b2
    · subst hb; simp only [beq_self_eq_true, ↓reduceIte, hsoEq, _root_.true_and]; by_cases ho : o1 = o2 <;> simp [ho]
    · simp [beq_false_of_ne hb, hb]

/-- Pointer equality/inequality (`==` / `!=`) between a live pointer and `NULL`. -/
theorem evalA_ptrCmp_ptr_null {op : BinOp} {l r : Expr} {ty : CTy}
    {b lo hi : Nat} {o : Int} (hop : op = .eq ∨ op = .ne) :
    iprop((evalA (GF := GF) prog env l (.ptr b o lo hi) ∧ evalA prog env r .null) ∧
        Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.binary op l r ty) (.int .i32 (if op = .eq then 0 else 1)) := by
  refine ((and_mono_left reads_and).trans reads_and).trans
    (reads_mono fun σ ⟨⟨hl, hr⟩, ⟨blk, hblk, _⟩⟩ loc addr hag haddr => ?_)
  obtain ⟨sv1, hev1, hto1⟩ := hl loc addr hag haddr
  obtain ⟨sv2, hev2, hto2⟩ := hr loc addr hag haddr
  obtain ⟨so, sub, rfl, _, _, _⟩ := toAbsVal_ptr hto1
  cases sv2 with
  | null =>
    rcases hop with rfl | rfl
    · exact ⟨.int .i32 0, by simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk], by decide⟩
    · exact ⟨.int .i32 1, by simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk], by decide⟩
  | _ => simp [toAbsVal] at hto2

/-- Pointer equality/inequality (`==` / `!=`) between `NULL` and a live pointer. -/
theorem evalA_ptrCmp_null_ptr {op : BinOp} {l r : Expr} {ty : CTy}
    {b lo hi : Nat} {o : Int} (hop : op = .eq ∨ op = .ne) :
    iprop((evalA (GF := GF) prog env l .null ∧ evalA prog env r (.ptr b o lo hi)) ∧
        Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.binary op l r ty) (.int .i32 (if op = .eq then 0 else 1)) := by
  refine ((and_mono_left reads_and).trans reads_and).trans
    (reads_mono fun σ ⟨⟨hl, hr⟩, ⟨blk, hblk, _⟩⟩ loc addr hag haddr => ?_)
  obtain ⟨sv1, hev1, hto1⟩ := hl loc addr hag haddr
  obtain ⟨sv2, hev2, hto2⟩ := hr loc addr hag haddr
  obtain ⟨so, sub, rfl, _, _, _⟩ := toAbsVal_ptr hto2
  cases sv1 with
  | null =>
    rcases hop with rfl | rfl
    · exact ⟨.int .i32 0, by simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk], by decide⟩
    · exact ⟨.int .i32 1, by simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk], by decide⟩
  | _ => simp [toAbsVal] at hto1

/-- Pointer equality/inequality (`==` / `!=`) between `NULL` and `NULL`. -/
theorem evalA_ptrCmp_null_null {op : BinOp} {l r : Expr} {ty : CTy}
    (hop : op = .eq ∨ op = .ne) :
    iprop(evalA (GF := GF) prog env l .null ∧ evalA prog env r .null)
    ⊢ evalA prog env (.binary op l r ty) (.int .i32 (if op = .eq then 1 else 0)) := by
  refine reads_and.trans (reads_mono fun σ ⟨hl, hr⟩ loc addr hag haddr => ?_)
  obtain ⟨sv1, hev1, hto1⟩ := hl loc addr hag haddr
  obtain ⟨sv2, hev2, hto2⟩ := hr loc addr hag haddr
  cases sv1 with
  | null =>
    cases sv2 with
    | null =>
      rcases hop with rfl | rfl
      · exact ⟨.int .i32 1, by simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith], by decide⟩
      · exact ⟨.int .i32 0, by simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith], by decide⟩
    | _ => simp [toAbsVal] at hto2
  | _ => simp [toAbsVal] at hto1

/-- `return e` with general `evalA` and no address-taken stack blocks (`blks = []`). -/
theorem wpA_ret_eval_nil {e : Expr} {av av' : AbsVal} {F : IProp GF} {R : AbsVal → IProp GF}
    {Q' : Stmt → Frame → IProp GF} [hQ : RetAccepts prog c F R Q']
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(evalA prog env e av ∧ (F -∗ R av'))
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env [] Q' := by
  iintro H
  iapply wpA_ret_at_frame (hQ.ret_accepts (some e)) hcast
  isplit
  · icases H with ⟨He, -⟩; iexact He
  · icases H with ⟨-, Hr⟩
    iintro Hf
    isplitr
    · iapply stackRes_nil
    · iapply Hr $$ Hf

/-- `return e` with general `evalA` and arbitrary `blks`. -/
theorem wpA_ret_eval_frame {e : Expr} {av av' : AbsVal} {F : IProp GF} {R : AbsVal → IProp GF}
    {Q' : Stmt → Frame → IProp GF} [hQ : RetAccepts prog c F R Q']
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(evalA prog env e av ∧ (F -∗ stackRes blks ∗ R av'))
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env blks Q' :=
  wpA_ret_at_frame (hQ.ret_accepts (some e)) hcast

open Logic.Interface.Libc in
/-- `dst = strcmp(s1, s2)` on two disjoint NUL-terminated byte slices backed by readable metadata
`M1` and `M2`: preserves all four resources and binds `dst` to `r` matching `cmpBytesPure`. -/
theorem wpA_strcmp_sep {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {b1 b2 lo1 hi1 lo2 hi2 sz1 sz2 : Nat} {off1 off2 : Int}
    {s1 s2 : List UInt8} (M1 M2 : Heaplet → Prop)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM1 : ∀ h, M1 h → c99ReadableBlock b1 sz1 h)
    (hM2 : ∀ h, M2 h → c99ReadableBlock b2 sz2 h)
    (hname : sym.name = "strcmp") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip
        ([AbsVal.ptr b1 off1 lo1 hi1, .ptr b2 off2 lo2 hi2].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hNoNul1 : s1.all (· != 0) = true) (hNoNul2 : s2.all (· != 0) = true)
    (hLen1 : s1.length < 2 ^ 63) (hLen2 : s2.length < 2 ^ 63)
    (hoff1 : 0 ≤ off1) (hlo1 : lo1 ≤ off1.toNat) (hhi1 : off1.toNat + s1.length + 1 ≤ hi1) (hsz1 : hi1 ≤ sz1)
    (hoff2 : 0 ≤ off2) (hlo2 : lo2 ≤ off2.toNat) (hhi2 : off2.toNat + s2.length + 1 ≤ hi2) (hsz2 : hi2 ≤ sz2)
    (hdst : ∀ r : Int, IntKind.i32.minVal ≤ r → r ≤ IntKind.i32.maxVal →
      castLocal tysL dst (.int .i32 r) = some (.int .i32 r)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.ptr b1 off1 lo1 hi1, .ptr b2 off2 lo2 hi2]) ∧
      (lift M1 ∗ lift (c99ByteSlice b1 off1 (s1.map some ++ [some 0])) ∗
       lift M2 ∗ lift (c99ByteSlice b2 off2 (s2.map some ++ [some 0])) ∗
        ▷ (∀ r : Int,
            ⌜IntKind.i32.minVal ≤ r ∧ r ≤ IntKind.i32.maxVal ∧
              (cmpBytesPure (s1 ++ [0]) (s2 ++ [0]) = 0 ↔ r = 0) ∧
              (cmpBytesPure (s1 ++ [0]) (s2 ++ [0]) < 0 ↔ r < 0)⌝ -∗
            lift M1 -∗ lift (c99ByteSlice b1 off1 (s1.map some ++ [some 0])) -∗
            lift M2 -∗ lift (c99ByteSlice b2 off2 (s2.map some ++ [some 0])) -∗
            wpA prog ext K c .skip k tysL (env.update dst (.int .i32 r)) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  let P1 : Heaplet → Prop :=
    @Logic.Interface.IProp.sep Heaplet _ M1 (c99ByteSlice b1 off1 (s1.map some ++ [some 0]))
  let P2 : Heaplet → Prop :=
    @Logic.Interface.IProp.sep Heaplet _ M2 (c99ByteSlice b2 off2 (s2.map some ++ [some 0]))
  let P : Heaplet → Prop := @Logic.Interface.IProp.sep Heaplet _ P1 P2
  have hP : ∀ h, P h → c99ReadableBlock b1 sz1 h ∧ c99ReadableBlock b2 sz2 h ∧
      (@Logic.Interface.IProp.sep Heaplet _
        (c99ByteSlice b1 off1 (s1.map some ++ [some 0])) (fun _ => True)) h ∧
      (@Logic.Interface.IProp.sep Heaplet _
        (c99ByteSlice b2 off2 (s2.map some ++ [some 0])) (fun _ => True)) h := by
    rintro _ ⟨h1, h2, hc12, rfl, ⟨hm1, hb1, hc1, rfl, hM1', hB1'⟩, ⟨hm2, hb2, hc2, rfl, hM2', hB2'⟩⟩
    have hR1 := c99Readable_mono_left _ _ _ _ hc12 (c99Readable_mono_left _ _ _ _ hc1 (hM1 _ hM1'))
    have hR2 := c99Readable_mono_right _ _ _ _ hc12 (c99Readable_mono_left _ _ _ _ hc2 (hM2 _ hM2'))
    have ⟨hcB1_h2, hcM1_B1h2⟩ := Heaplet.compat_assoc hm1 hb1 (Heaplet.op hm2 hb2) hc1 hc12
    have hS1 : (@Logic.Interface.IProp.sep Heaplet _
        (c99ByteSlice b1 off1 (s1.map some ++ [some 0])) (fun _ => True))
        (Heaplet.op (Heaplet.op hm1 hb1) (Heaplet.op hm2 hb2)) := by
      have hc1' := Heaplet.compat_symm _ _ hc1
      have hc12' : Heaplet.compat (Heaplet.op hb1 hm1) (Heaplet.op hm2 hb2) := by
        rwa [Heaplet.op_comm hb1 hm1 hc1']
      have ⟨_, hcB1_rest⟩ := Heaplet.compat_assoc hb1 hm1 (Heaplet.op hm2 hb2) hc1' hc12'
      refine ⟨hb1, Heaplet.op hm1 (Heaplet.op hm2 hb2), hcB1_rest, ?_, hB1', trivial⟩
      change Heaplet.op (Heaplet.op hm1 hb1) (Heaplet.op hm2 hb2) =
        Heaplet.op hb1 (Heaplet.op hm1 (Heaplet.op hm2 hb2))
      rw [Heaplet.op_comm hm1 hb1 hc1, Heaplet.op_assoc hb1 hm1 _ hc1' hc12']
    have hS2 : (@Logic.Interface.IProp.sep Heaplet _
        (c99ByteSlice b2 off2 (s2.map some ++ [some 0])) (fun _ => True))
        (Heaplet.op (Heaplet.op hm1 hb1) (Heaplet.op hm2 hb2)) := by
      have hc21 := Heaplet.compat_symm _ _ hc12
      have hc2' := Heaplet.compat_symm _ _ hc2
      have hc21' : Heaplet.compat (Heaplet.op hb2 hm2) (Heaplet.op hm1 hb1) := by
        rwa [Heaplet.op_comm hb2 hm2 hc2']
      have ⟨_, hcB2_rest⟩ := Heaplet.compat_assoc hb2 hm2 (Heaplet.op hm1 hb1) hc2' hc21'
      refine ⟨hb2, Heaplet.op hm2 (Heaplet.op hm1 hb1), hcB2_rest, ?_, hB2', trivial⟩
      change Heaplet.op (Heaplet.op hm1 hb1) (Heaplet.op hm2 hb2) =
        Heaplet.op hb2 (Heaplet.op hm2 (Heaplet.op hm1 hb1))
      rw [Heaplet.op_comm (Heaplet.op hm1 hb1) (Heaplet.op hm2 hb2) hc12,
          Heaplet.op_comm hm2 hb2 hc2, Heaplet.op_assoc hb2 hm2 _ hc2' hc21']
    exact ⟨hR1, hR2, hS1, hS2⟩
  let S := strcmpSummary (c99Logic (extRel ext)) b1 b2 sz1 sz2 off1 off2 s1 s2 P
  have hdst' : ∀ rv h', S.post [.ptr b1 off1 lo1 hi1, .ptr b2 off2 lo2 hi2] rv h' →
      ∃ e', bindRet tysL env (some dst) rv = some e' := by
    intro rv h' hp
    rcases hp with ⟨_, _, _, _, ⟨⟨r, rfl, hlo, hhi, _, _⟩, _⟩, _⟩
    exact ⟨env.update dst (.int .i32 r), by simp [bindRet, hdst r hlo hhi]⟩
  iintro H
  iapply wpA_call_ext S hnfn (hname ▸ hMem.hStrcmp b1 b2 sz1 sz2 off1 off2 s1 s2 P hP)
    hlen hcast hdst'
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨HM1, Hbs1, HM2, Hbs2, Hk⟩⟩
    isplitl [HM1 Hbs1 HM2 Hbs2]
    · dsimp only [S, strcmpSummary, c99Logic, P, P1, P2]
      iapply (lift_pure_sep _ _).mpr
      isplitr
      · ipureintro
        exact ⟨lo1, hi1, lo2, hi2, rfl, hNoNul1, hNoNul2, hLen1, hLen2,
          hoff1, hlo1, hhi1, hsz1, hoff2, hlo2, hhi2, hsz2⟩
      · iapply (lift_sep _ _).mpr
        isplitl [HM1 Hbs1]; · iapply (lift_sep _ _).mpr; iframe
        · iapply (lift_sep _ _).mpr; iframe
    · iintro !> %rv %env'' %hbr Hout
      dsimp only [S, strcmpSummary, c99Logic, P, P1, P2]
      icases (lift_pure_sep _ _).mp $$ Hout with ⟨%hrv, Hout⟩
      rcases hrv with ⟨r, rfl, hlo, hhi, heq0, hlt0⟩
      simp only [bindRet, hdst r hlo hhi, Option.map_some, Option.some.injEq] at hbr; subst hbr
      icases (lift_sep _ _).mp $$ Hout with ⟨HP1, HP2⟩
      icases (lift_sep _ _).mp $$ HP1 with ⟨HM1, Hbs1⟩
      icases (lift_sep _ _).mp $$ HP2 with ⟨HM2, Hbs2⟩
      iapply Hk $$ %r %(⟨hlo, hhi, heq0, hlt0⟩) HM1 Hbs1 HM2 Hbs2

/-- `cmpBytesPure a b = 0 ↔ a = b`. -/
theorem cmpBytesPure_eq_zero_iff : ∀ a b : List UInt8,
    Logic.Interface.Libc.cmpBytesPure a b = 0 ↔ a = b
  | [], [] => by simp [Logic.Interface.Libc.cmpBytesPure]
  | [], _ :: _ => by simp [Logic.Interface.Libc.cmpBytesPure]
  | _ :: _, [] => by simp [Logic.Interface.Libc.cmpBytesPure]
  | x :: xs, y :: ys => by
    simp only [Logic.Interface.Libc.cmpBytesPure]
    by_cases h : x = y
    · subst h; simp [cmpBytesPure_eq_zero_iff xs ys]
    · have hne : (x == y) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, h, false_and, iff_false]
      split <;> decide

/-- `cmpBytesPure (s1 ++ [0]) (s2 ++ [0]) = 0 ↔ s1 = s2`. -/
theorem cmpBytesPure_cstr_eq_zero_iff (s1 s2 : List UInt8) :
    Logic.Interface.Libc.cmpBytesPure (s1 ++ [0]) (s2 ++ [0]) = 0 ↔ s1 = s2 := by
  rw [cmpBytesPure_eq_zero_iff, List.append_cancel_right_eq]

/-- Whether `ty` contains no `struct`/`union` tag references (so its layout ignores `TypeEnv`). -/
def tyNoTags : CTy → Bool
  | .void | .bool | .int _ | .flt _ | .ptr _ | .fnPtr _ _ _ => true
  | .const_ t | .array t _ => tyNoTags t
  | .structTy _ | .unionTy _ => false

private theorem tyNoTags_unqual : ∀ ty : CTy, tyNoTags ty = true → tyNoTags ty.unqual = true
  | .const_ t, h => tyNoTags_unqual t h
  | .void, h | .bool, h | .int _, h | .flt _, h | .ptr _, h | .fnPtr _ _ _, h
  | .array _ _, h | .structTy _, h | .unionTy _, h => h

private theorem sizeofTy_noTags (tags : TypeEnv) : ∀ ty : CTy, tyNoTags ty = true →
    sizeofTy tags ty = sizeofTy {} ty
  | .const_ t, h => sizeofTy_noTags tags t h
  | .array t n, h => by simp only [sizeofTy]; rw [sizeofTy_noTags tags t h]
  | .void, _ | .bool, _ | .int _, _ | .flt _, _ | .ptr _, _ | .fnPtr _ _ _, _ => rfl
  | .structTy _, h | .unionTy _, h => by simp [tyNoTags] at h

mutual
private theorem evalPureConstInit_noTags (tags : TypeEnv) :
    ∀ (ty : CTy) (gi : GlobalInit), tyNoTags ty = true →
      evalPureConstInit tags ty gi = evalPureConstInit {} ty gi
  | ty, .zero, h => by simp [evalPureConstInit, sizeofTy_noTags tags _ (tyNoTags_unqual ty h)]
  | ty, .nil, h => by simp [evalPureConstInit, sizeofTy_noTags tags _ (tyNoTags_unqual ty h)]
  | _, .expr (.strLit _), _ => rfl
  | _, .expr (.intLit _ _), _ => rfl
  | ty, .cons hd tl, h => by
    unfold evalPureConstInit
    have hu := tyNoTags_unqual ty h
    cases hty : ty.unqual with
    | array elemTy n =>
      rw [hty] at hu
      cases n with
      | zero => rfl
      | succ n' =>
        have ih1 := evalPureConstInit_noTags tags elemTy hd hu
        have ih2 := evalPureArrayInit_noTags tags elemTy n' tl hu
        simp only [ih1, ih2]
    | _ => rfl
  | _, .expr (.fltLit _ _), _ | _, .expr (.nullPtr _), _ | _, .expr (.var _ _), _
  | _, .expr (.addrOfLocal _ _), _ | _, .expr (.addrOfGlobal _ _), _
  | _, .expr (.addrOfFn _ _ _ _), _ | _, .expr (.unary _ _ _), _
  | _, .expr (.binary _ _ _ _), _ | _, .expr (.cast _ _), _ | _, .expr (.ptrAdd _ _ _), _
  | _, .expr (.ptrDiff _ _ _), _ | _, .expr (.fieldAddr _ _ _), _
  | _, .expr (.vaArg _ _), _ | _, .unionField _ _, _ => rfl

private theorem evalPureArrayInit_noTags (tags : TypeEnv) :
    ∀ (elemTy : CTy) (n : Nat) (gi : GlobalInit), tyNoTags elemTy = true →
      evalPureArrayInit tags elemTy n gi = evalPureArrayInit {} elemTy n gi
  | _, 0, _, _ => by simp [evalPureArrayInit]
  | elemTy, n + 1, .nil, h => by
    simp [evalPureArrayInit, sizeofTy_noTags tags _ (tyNoTags_unqual elemTy h)]
  | elemTy, n + 1, .zero, h => by
    simp [evalPureArrayInit, sizeofTy_noTags tags _ (tyNoTags_unqual elemTy h)]
  | elemTy, n + 1, .cons g gs, h => by
    simp only [evalPureArrayInit, evalPureConstInit_noTags tags elemTy g h,
      evalPureArrayInit_noTags tags elemTy n gs h]
  | _, _ + 1, .expr _, _ | _, _ + 1, .unionField _ _, _ => rfl
end

/-- `evalPureConstBytes` on any tag-free `const` global table is independent of `prog.tags`,
so concrete tables reduce via `rw [evalPureConstBytes_noTags _ _ rfl]; decide`. -/
theorem evalPureConstBytes_noTags (tags : TypeEnv) (g : GlobalDef) (h : tyNoTags g.ty = true) :
    evalPureConstBytes tags g = evalPureConstBytes {} g := by
  unfold evalPureConstBytes
  cases g.init? with
  | some gi => exact evalPureConstInit_noTags tags g.ty gi h
  | none => cases g.initBytes? <;> simp [sizeofTy_noTags tags g.ty h]

/-- Optional NUL-terminated C string (`none` ↦ `NULL`, `some s` ↦ readable NUL-terminated string). -/
def c99OptCStr (p : AbsVal) (s? : Option (List UInt8)) : IProp GF :=
  match s? with
  | none => iprop(⌜p = .null⌝)
  | some s => iprop(∃ (b sz lo hi : Nat) (off : Int) (w : Bool),
      ⌜p = .ptr b off lo hi ∧ s.all (· != 0) = true ∧ s.length < 2 ^ 63 ∧
        0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + s.length + 1 ≤ hi ∧ hi ≤ sz ∧ hi < 2 ^ 63⌝ ∗
      lift (c99SharedBlock b sz w) ∗ lift (c99ByteSlice b off (s.map some ++ [some 0])))

/-! ## Address-of-local, heap/stack struct lifting & `StrnReadable`/`CstrReadable` -/

/-- Evaluating `&local` for an address-taken local bound in `env.addrs` with size `sz`. -/
theorem evalA_addrOfLocal {name : String} {ty : CTy} {b sz : Nat}
    (haddr : env.addrs name = some (b, sz)) :
    Reads (GF := GF) (ReadableAt (prog := prog) b sz) ⊢
      evalA prog env (.addrOfLocal name ty) (.ptr b 0 0 sz) := by
  refine reads_mono fun σ ⟨blk, hblk, hbsz⟩ _ addr _ haddrA => ?_
  obtain ⟨lty, hlty⟩ := haddrA name b sz haddr
  refine ⟨.ptr b 0 (Mem.fullSubObj blk), ?_, ?_⟩
  · simp [Eval.evalExpr, hlty, hblk]
  · simp [toAbsVal, Mem.fullSubObj, hbsz]

/-- Duplicate `c99BlockAligned b 16` from `.libcHeap` block ownership (`malloc`/`calloc`/`realloc`). -/
theorem lift_blockOwned_heap_dup_aligned (b sz : Nat) :
    lift (GF := GF) (c99BlockOwned b .libcHeap sz) ⊢
      iprop(lift (c99BlockOwned b .libcHeap sz) ∗ lift (c99BlockAligned b 16)) :=
  (lift_mono (c99BlockOwned_heap_dup_aligned b sz)).trans (lift_sep _ _).mp

/-- Duplicate `c99BlkSizeGe b hi` from `c99BlockOwned b dom sz` when `hi ≤ sz`. -/
theorem lift_blockOwned_dup_blkSizeGe (b : Nat) (dom : AllocDomain) (sz hi : Nat) (hle : hi ≤ sz) :
    lift (GF := GF) (c99BlockOwned b dom sz) ⊢
      iprop(lift (c99BlockOwned b dom sz) ∗ lift (c99BlkSizeGe b hi)) :=
  (lift_mono (c99BlockOwned_dup_blkSizeGe b dom sz hi hle)).trans (lift_sep _ _).mp

/-- Convert an uninitialized byte slice of an owned aligned block into `c99PointsTo`, keeping
`c99BlockOwned` and `c99BlockAligned` intact. -/
theorem lift_byteSlice_to_pointsTo_owned_aligned {tags : TypeEnv} {b : Nat} {dom : AllocDomain}
    {sz al : Nat} {off : Int} {ty : CTy}
    (hoff : 0 ≤ off) (hszPos : 0 < sizeofTy tags ty.unqual)
    (hhi : off.toNat + sizeofTy tags ty.unqual ≤ sz)
    (halDiv : alignofTy tags ty.unqual ∣ al)
    (hoffAl : off.toNat % alignofTy tags ty.unqual = 0) :
    iprop(lift (GF := GF) (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b off (List.replicate (sizeofTy tags ty.unqual) none)))
    ⊢ iprop(lift (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99PointsTo tags b off ty none)) := by
  iintro ⟨Ho, Ha, Hbs⟩
  ihave Hcomb : lift (@Logic.Interface.IProp.sep Heaplet _
      (@Logic.Interface.IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlockAligned b al))
      (c99ByteSlice b off (List.replicate (sizeofTy tags ty.unqual) none))) $$ [Ho Ha Hbs]
  · iapply (lift_sep _ _).mpr
    isplitr [Hbs]
    · iapply (lift_sep _ _).mpr; iframe
    · iexact Hbs
  ihave Hout := lift_mono (c99ByteSlice_to_pointsTo_of_owned_aligned (tags := tags)
    hoff hszPos hhi halDiv hoffAl) $$ Hcomb
  icases (lift_sep _ _).mp $$ Hout with ⟨Hoa, Hpt⟩
  icases (lift_sep _ _).mp $$ Hoa with ⟨Ho, Ha⟩
  iframe

/-- Convert any `c99PointsTo` back into an uninitialized `c99ByteSlice` (for `free`/`freeStack`). -/
theorem lift_pointsTo_to_byteSlice {tags : TypeEnv} {b : Nat} {off : Int} {ty : CTy}
    {v? : Option AbsVal} :
    lift (GF := GF) (c99PointsTo tags b off ty v?) ⊢
      lift (c99ByteSlice b off (List.replicate (sizeofTy tags ty.unqual) none)) := by
  iintro Hp
  ihave Hsep := lift_mono (c99PointsTo_to_byteSlice_sep tags b off ty v?) $$ Hp
  icases (lift_sep _ _).mp $$ Hsep with ⟨Hbs, -⟩
  iexact Hbs

/-- A concrete byte slice covering `[off, off + n)` inside `[lo, hi)` establishes `StrnReadable`. -/
theorem reads_strnReadable_of_slice {b : BlockId} {baseOff off : Int} {lo hi n : Nat}
    {bs : List UInt8}
    (h0 : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + n ≤ hi)
    (_hbase : 0 ≤ baseOff) (hle : baseOff.toNat ≤ off.toNat)
    (hlen : off.toNat - baseOff.toNat + n ≤ bs.length) :
    iprop(Reads (LiveAt (prog := prog) b hi) ∧
        lift (c99ByteSlice b baseOff (bs.map some)))
    ⊢ Reads (prog := prog) (fun σ => StrnReadable σ.m b off lo hi n) := by
  have hbytes : lift (GF := GF) (c99ByteSlice b baseOff (bs.map some)) ⊢
      Reads (prog := prog) (fun σ => ∀ blk, σ.m.blocks b = some blk →
        ∀ i (hi' : i < bs.length), blk.bytes (baseOff.toNat + i) = .byte (bs[i]'hi')) := by
    refine reads_lift fun σ h F hSl hop blk hblk i hi' => ?_
    rcases hSl with ⟨_, raw, ⟨hrLen, hrMatch⟩, rfl⟩
    have hiMap : i < (bs.map some).length := by rw [List.length_map]; exact hi'
    have hiR : i < raw.length := by omega
    have hbyte := hrMatch i hiMap
    simp only [List.getElem_map] at hbyte
    have hget : (Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat raw) F).bytes
        (b, baseOff.toNat + i) = some (.byte (bs[i]'hi')) := by
      have hsub : baseOff.toNat + i - baseOff.toNat = i := Nat.add_sub_cancel_left _ _
      have hlt : baseOff.toNat + i < baseOff.toNat + raw.length := by omega
      simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofBytesOnly, beq_self_eq_true,
        Nat.le_add_right, hlt, and_self, ↓reduceIte, hsub, hbyte]
    obtain ⟨blk2, hblk2, _, hbeq⟩ := hop.2.1.2.1 b (baseOff.toNat + i) (.byte (bs[i]'hi')) hget
    rw [hblk] at hblk2; cases hblk2
    exact hbeq
  refine (and_mono_right hbytes).trans (reads_and.trans (reads_mono fun σ ⟨⟨blk, hblk, hsz⟩, hby⟩ => ?_))
  refine ⟨blk, hblk, h0, hlo, hsz, .inl ⟨hhi, fun i hiN => ?_⟩⟩
  have hidx : off.toNat - baseOff.toNat + i < bs.length := by omega
  have heq : baseOff.toNat + (off.toNat - baseOff.toNat + i) = off.toNat + i := by omega
  exact ⟨bs[off.toNat - baseOff.toNat + i]'hidx, heq ▸ hby blk hblk _ hidx⟩

/-- A NUL-terminated concrete byte slice establishes `CstrReadable`. -/
theorem reads_cstrReadable_of_slice {b : BlockId} {baseOff off : Int} {lo hi : Nat}
    {bs : List UInt8} {str : List UInt8}
    (h0 : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + str.length + 1 ≤ hi)
    (_hbase : 0 ≤ baseOff) (hle : baseOff.toNat ≤ off.toNat)
    (hsub : bs.drop (off.toNat - baseOff.toNat) = str ++ [0] ++ bs.drop (off.toNat - baseOff.toNat + str.length + 1))
    (hnz : str.all (· != 0) = true) :
    iprop(Reads (LiveAt (prog := prog) b hi) ∧
        lift (c99ByteSlice b baseOff (bs.map some)))
    ⊢ Reads (prog := prog) (fun σ => CstrReadable σ.m b off lo hi str) := by
  have hbytes : lift (GF := GF) (c99ByteSlice b baseOff (bs.map some)) ⊢
      Reads (prog := prog) (fun σ => ∀ blk, σ.m.blocks b = some blk →
        ∀ i (hi' : i < bs.length), blk.bytes (baseOff.toNat + i) = .byte (bs[i]'hi')) := by
    refine reads_lift fun σ h F hSl hop blk hblk i hi' => ?_
    rcases hSl with ⟨_, raw, ⟨hrLen, hrMatch⟩, rfl⟩
    have hiMap : i < (bs.map some).length := by rw [List.length_map]; exact hi'
    have hiR : i < raw.length := by omega
    have hbyte := hrMatch i hiMap
    simp only [List.getElem_map] at hbyte
    have hget : (Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat raw) F).bytes
        (b, baseOff.toNat + i) = some (.byte (bs[i]'hi')) := by
      have hsub' : baseOff.toNat + i - baseOff.toNat = i := Nat.add_sub_cancel_left _ _
      have hlt : baseOff.toNat + i < baseOff.toNat + raw.length := by omega
      simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofBytesOnly, beq_self_eq_true,
        Nat.le_add_right, hlt, and_self, ↓reduceIte, hsub', hbyte]
    obtain ⟨blk2, hblk2, _, hbeq⟩ := hop.2.1.2.1 b (baseOff.toNat + i) (.byte (bs[i]'hi')) hget
    rw [hblk] at hblk2; cases hblk2
    exact hbeq
  have hlenBs : off.toNat - baseOff.toNat + str.length + 1 ≤ bs.length := by
    have := congrArg List.length hsub
    simp only [List.length_drop, List.length_append, List.length_singleton] at this
    omega
  refine (and_mono_right hbytes).trans (reads_and.trans (reads_mono fun σ ⟨⟨blk, hblk, hsz⟩, hby⟩ => ?_))
  refine ⟨blk, hblk, h0, hlo, hhi, hsz, fun i hi' => ?_, ?_⟩
  · have hnzI : str[i]'hi' ≠ 0 := by
      have := List.all_eq_true.mp hnz (str[i]'hi') (List.getElem_mem hi')
      simpa using this
    have hidx : off.toNat - baseOff.toNat + i < bs.length := by omega
    have hgetDrop : bs[off.toNat - baseOff.toNat + i]'hidx = str[i]'hi' := by
      have h1 : bs[off.toNat - baseOff.toNat + i]'hidx =
          (bs.drop (off.toNat - baseOff.toNat))[i]'(by simp; omega) :=
        (List.getElem_drop (i := off.toNat - baseOff.toNat) (j := i) (xs := bs) (h := by simp; omega)).symm
      rw [h1]
      have h2 : (bs.drop (off.toNat - baseOff.toNat))[i]? = some (str[i]'hi') := by
        rw [hsub, List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
      rw [List.getElem?_eq_getElem (by simp; omega)] at h2
      exact Option.some.inj h2
    have hoffEq : baseOff.toNat + (off.toNat - baseOff.toNat + i) = off.toNat + i := by omega
    exact ⟨hnzI, by rw [← hoffEq, hby blk hblk _ hidx, hgetDrop]⟩
  · have hidx : off.toNat - baseOff.toNat + str.length < bs.length := by omega
    have hgetNul : bs[off.toNat - baseOff.toNat + str.length]'hidx = 0 := by
      have h1 : bs[off.toNat - baseOff.toNat + str.length]'hidx =
          (bs.drop (off.toNat - baseOff.toNat))[str.length]'(by simp; omega) :=
        (List.getElem_drop (i := off.toNat - baseOff.toNat) (j := str.length) (xs := bs)
          (h := by simp; omega)).symm
      rw [h1]
      have h2 : (bs.drop (off.toNat - baseOff.toNat))[str.length]? = some (0 : UInt8) := by
        rw [hsub, List.getElem?_append_left (by simp),
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      rw [List.getElem?_eq_getElem (by simp; omega)] at h2
      exact Option.some.inj h2
    have hoffEq : baseOff.toNat + (off.toNat - baseOff.toNat + str.length) = off.toNat + str.length := by omega
    rw [← hoffEq, hby blk hblk _ hidx, hgetNul]

/-- An exact NUL-terminated byte slice `str.map some ++ [some 0]` establishes `CstrReadable`. -/
theorem reads_cstrReadable_of_cstr {b : BlockId} {off : Int} {lo hi : Nat} {str : List UInt8}
    (h0 : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + str.length + 1 ≤ hi)
    (hnz : str.all (· != 0) = true) :
    iprop(Reads (LiveAt (prog := prog) b hi) ∧
        lift (c99ByteSlice b off (str.map some ++ [some 0])))
    ⊢ Reads (prog := prog) (fun σ => CstrReadable σ.m b off lo hi str) := by
  have hmap : str.map some ++ [some (0 : UInt8)] = (str ++ [0]).map some := by simp
  rw [hmap]
  exact reads_cstrReadable_of_slice (bs := str ++ [0]) h0 hlo hhi h0 (Nat.le_refl _)
    (by simp) hnz

/-- `CstrReadable` implies `StrnReadable` for every length `n` (stops at NUL if `str.length < n`). -/
theorem reads_strnReadable_of_cstrReadable {b : BlockId} {off : Int} {lo hi n : Nat}
    {str : List UInt8} :
    Reads (GF := GF) (prog := prog) (fun σ => CstrReadable σ.m b off lo hi str) ⊢
      Reads (prog := prog) (fun σ => StrnReadable σ.m b off lo hi n) := by
  refine reads_mono fun σ ⟨blk, hblk, h0, hlo, hhi, hsz, hby, hnul⟩ => ?_
  refine ⟨blk, hblk, h0, hlo, hsz, ?_⟩
  by_cases hlt : str.length < n
  · right
    exact ⟨str.length, hlt, hhi, hnul, fun i hi' => ⟨str[i]'hi', (hby i hi').2⟩⟩
  · left
    exact ⟨by omega, fun i hiN => ⟨str[i]'(by omega), (hby i (by omega)).2⟩⟩

/-- A read-only `.rodata` string literal `c99IsRoCStr (.ptr b 0 0 (s.length + 1)) s` establishes
`CstrReadable` when `s` contains no embedded NUL. -/
theorem reads_cstrReadable_of_roCStr {b : BlockId} {s : List UInt8}
    (hnz : s.all (· != 0) = true) :
    lift (GF := GF) (c99IsRoCStr (.ptr b 0 0 (s.length + 1)) s) ⊢
      Reads (prog := prog) (fun σ => CstrReadable σ.m b 0 0 (s.length + 1) s) := by
  refine reads_lift fun σ h F hro hop => ?_
  rcases hro with ⟨b', hptr, rfl⟩
  cases hptr
  have hhas := hop.2.1.2.2.2.1 b s (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofRoStr])
  rcases hhas with ⟨_, blk, hblk, _, _, hsz, hby, hnul⟩
  refine ⟨blk, hblk, by omega, by omega, by omega, by omega, fun i hi => ?_, by simpa using hnul⟩
  have hnzI : s[i]'hi ≠ 0 := by
    have := List.all_eq_true.mp hnz (s[i]'hi) (List.getElem_mem hi)
    simpa using this
  exact ⟨hnzI, by simpa using hby i hi⟩

/-- Logical negation `!e` of an expression evaluated through `evalA`. -/
theorem evalA_logNot {e : Expr} {ty : CTy} {v : AbsVal} {b : Bool}
    (ht : Interface.PureEval.isTruthy v = some b) :
    evalA (GF := GF) prog env e v ⊢
      evalA prog env (.unary .logNot e ty) (.int .i32 (if b then 0 else 1)) := by
  refine reads_mono fun σ h loc addr hag haddr => ?_
  obtain ⟨sv, hev, hto⟩ := h loc addr hag haddr
  have hst := isTruthy_sound hto ht
  exact ⟨.int .i32 (if b then 0 else 1), by simp [Eval.evalExpr, hev, hst], by cases b <;> rfl⟩

/-- Split an allocated 16-byte block into `c99BlkSizeGe b 16` plus two 8-byte `fieldPt`s at
offsets `0` and `8` (`timeval`, `curl_slist`, `Curl_str`, …). -/
theorem struct2_of_alloc {tags : TypeEnv} {b al : Nat} {dom : AllocDomain}
    {tag f0 f1 : String} {ty0 ty1 : CTy}
    (hfl0 : FieldOk tags 0 0 16 tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 16 tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = 8) (hsz1 : sizeofTy tags ty1.unqual = 8)
    (hal0 : alignofTy tags ty0.unqual ∣ al) (hal1 : alignofTy tags ty1.unqual ∣ al)
    (ho1 : alignofTy tags ty1.unqual ∣ 8) :
    iprop(lift (GF := GF) (c99BlockOwned b dom 16) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b 0 (List.replicate 16 none)))
    ⊢ iprop(lift (c99BlockOwned b dom 16) ∗ lift (c99BlkSizeGe b 16) ∗
        fieldPt tags b 0 0 16 tag f0 ty0 none ∗ fieldPt tags b 0 0 16 tag f1 ty1 none) := by
  iintro ⟨Hown, Hal, Hbs⟩
  icases (lift_blockOwned_dup_blkSizeGe b dom 16 16 (Nat.le_refl _)) $$ Hown with ⟨Hown, Hsz⟩
  rw [show (List.replicate 16 (none : Option UInt8)) = List.replicate 8 none ++ List.replicate 8 none by decide]
  icases (lift_byteSlice_split b 0 (List.replicate 8 none) (List.replicate 8 none)).mp $$ Hbs with ⟨Hbs0, Hbs8⟩
  simp only [List.length_replicate, Int.zero_add]
  have hTo0 := fieldPt_of_byteSlice_owned_aligned (GF := GF) (tags := tags) (b := b) (dom := dom) (sz := 16) (al := al)
    hfl0 (by omega) (Nat.le_refl _) hal0 (by simp)
  have hTo1 := fieldPt_of_byteSlice_owned_aligned (GF := GF) (tags := tags) (b := b) (dom := dom) (sz := 16) (al := al)
    hfl1 (by omega) (Nat.le_refl _) hal1 (by simpa using Nat.mod_eq_zero_of_dvd ho1)
  simp only [hsz0, hsz1, Int.toNat_zero, Nat.zero_add, Int.ofNat_zero] at hTo0 hTo1
  icases hTo0 $$ [$Hown $Hal $Hbs0] with ⟨Hown, Hal, Hf0⟩
  icases hTo1 $$ [$Hown $Hal $Hbs8] with ⟨Hown, _, Hf1⟩
  iframe

/-- Heap-allocated (`malloc(16)`) corollary of `struct2_of_alloc`. -/
theorem struct2_of_malloc {tags : TypeEnv} {b : Nat} {tag f0 f1 : String} {ty0 ty1 : CTy}
    (hfl0 : FieldOk tags 0 0 16 tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 16 tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = 8) (hsz1 : sizeofTy tags ty1.unqual = 8)
    (hal0 : alignofTy tags ty0.unqual ∣ 16) (hal1 : alignofTy tags ty1.unqual ∣ 16)
    (ho1 : alignofTy tags ty1.unqual ∣ 8) :
    iprop(lift (GF := GF) (c99BlockOwned b .libcHeap 16) ∗ lift (c99ByteSlice b 0 (List.replicate 16 none)))
    ⊢ iprop(lift (c99BlockOwned b .libcHeap 16) ∗ lift (c99BlkSizeGe b 16) ∗
        fieldPt tags b 0 0 16 tag f0 ty0 none ∗ fieldPt tags b 0 0 16 tag f1 ty1 none) := by
  iintro ⟨Hown, Hbs⟩
  icases lift_blockOwned_heap_dup_aligned b 16 $$ Hown with ⟨Hown, Hal⟩
  iapply struct2_of_alloc hfl0 hfl1 hsz0 hsz1 hal0 hal1 ho1
  iframe

/-- Reassemble two 8-byte `fieldPt`s at offsets `0` and `8` into an uninitialized 16-byte slice. -/
theorem struct2_to_byteSlice {tags : TypeEnv} {b : Nat} {tag f0 f1 : String} {ty0 ty1 : CTy}
    {v0? v1? : Option AbsVal}
    (hfl0 : FieldOk tags 0 0 16 tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 16 tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = 8) (hsz1 : sizeofTy tags ty1.unqual = 8) :
    iprop(fieldPt (GF := GF) tags b 0 0 16 tag f0 ty0 v0? ∗ fieldPt tags b 0 0 16 tag f1 ty1 v1?)
    ⊢ lift (c99ByteSlice b 0 (List.replicate 16 none)) := by
  iintro ⟨Hf0, Hf1⟩
  ihave H0 := fieldPt_to_byteSlice hfl0 $$ Hf0
  ihave H8 := fieldPt_to_byteSlice hfl1 $$ Hf1
  rw [show (List.replicate 16 (none : Option UInt8)) = List.replicate 8 none ++ List.replicate 8 none by decide]
  iapply (lift_byteSlice_split b 0 (List.replicate 8 none) (List.replicate 8 none)).mpr
  simp only [hsz0, hsz1, List.length_replicate, Int.toNat_zero, Nat.zero_add, Int.ofNat_zero, Int.zero_add]
  iframe

/-- Convert an allocated single-variable stack slot into a typed `c99PointsTo`. -/
theorem stackSlot_of_alloc {tags : TypeEnv} {b sz al : Nat} {ty : CTy}
    (hsz : sizeofTy tags ty.unqual = sz) (hszPos : 0 < sz) (hal : alignofTy tags ty.unqual ∣ al) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b 0 (List.replicate sz none)))
    ⊢ iprop(lift (c99BlockOwned b .stack sz) ∗ lift (c99PointsTo tags b 0 ty none)) := by
  iintro ⟨Ho, Ha, Hbs⟩
  have h := lift_byteSlice_to_pointsTo_owned_aligned (GF := GF) (tags := tags) (b := b) (off := 0)
    (dom := .stack) (sz := sz) (al := al) (ty := ty) (by omega) (by omega) (by omega) hal (by simp)
  rw [hsz] at h
  icases h $$ [$Ho $Ha $Hbs] with ⟨Ho, _, Hpt⟩
  iframe

/-- Convert an owned stack slot `c99BlockOwned ∗ c99PointsTo` back into `stackRes [b]`. -/
theorem stackSlot_to_stackRes {tags : TypeEnv} {b sz : Nat} {ty : CTy} {v? : Option AbsVal}
    (hsz : sizeofTy tags ty.unqual = sz) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack sz) ∗ lift (c99PointsTo tags b 0 ty v?))
    ⊢ stackRes [b] := by
  iintro ⟨Ho, Hpt⟩
  ihave Hbs := lift_pointsTo_to_byteSlice $$ Hpt
  iapply stackRes_singleton (sz := sz) (bs := List.replicate (sizeofTy tags ty.unqual) none) (by rw [List.length_replicate, hsz])
  iframe

end

end Logic
