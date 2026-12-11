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

/-- Block `b` has base address aligned to `al` bytes (`blk.baseAddr % al = 0`). -/
def AlignedAt {prog : Program} (b al : Nat) (σ : CState prog) : Prop :=
  ∀ blk, σ.m.blocks b = some blk → blk.baseAddr % al = 0

/-- `c99BlockAligned` witnesses `AlignedAt` without consuming the alignment certificate. -/
theorem reads_aligned {b al : Nat} :
    lift (GF := GF) (c99BlockAligned b al) ⊢ Reads (prog := prog) (AlignedAt b al) :=
  reads_lift fun _ _ F ha hop blk hblk => by
    rcases ha with ⟨bm, hmod, _, _, rfl⟩
    have hbi : (Heaplet.op (Heaplet.ofBlkInfo b bm) F).blkInfo b = some bm := by
      simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBlkInfo]
    have ⟨_, _, _, hbase, _⟩ := (hop.2.1.2.2.2.2.2.2.2.2 b bm hbi).2 blk hblk
    rwa [hbase]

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

theorem reads_live_le {b : Nat} {off : Int} {lo hi0 hi : Nat} (hle : hi ≤ hi0) :
    lift (GF := GF) (c99LivePtr (.ptr b off lo hi0)) ⊢ Reads (prog := prog) (LiveAt b hi) :=
  reads_live.trans (reads_mono fun _ ⟨blk, hblk, hsz⟩ => ⟨blk, hblk, by omega⟩)

theorem reads_live_of_pointsTo_blkSizeGe_le {tags : TypeEnv} {b : Nat} {off : Int} {hi0 hi : Nat}
    {ty : CTy} {v? : Option AbsVal} (hle : hi ≤ hi0) :
    iprop(lift (GF := GF) (c99PointsTo tags b off ty v?) ∗ lift (c99BlkSizeGe b hi0)) ⊢
      Reads (prog := prog) (LiveAt b hi) :=
  reads_live_of_pointsTo_blkSizeGe.trans (reads_mono fun _ ⟨blk, hblk, hsz⟩ => ⟨blk, hblk, by omega⟩)

theorem reads_live_of_fieldPt_blkSizeGe_le {tags : TypeEnv} {b : Nat} {off : Int} {lo hiF hi0 hi : Nat}
    {tag fld : String} {fty : CTy} {v? : Option AbsVal} (hle : hi ≤ hi0) :
    iprop(fieldPt (GF := GF) tags b off lo hiF tag fld fty v? ∗ lift (c99BlkSizeGe b hi0)) ⊢
      Reads (prog := prog) (LiveAt b hi) := by
  unfold fieldPt
  iintro ⟨⟨%fl, _, Hpt⟩, Hge⟩
  iapply reads_live_of_pointsTo_blkSizeGe_le hle; iframe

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
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hna : ∀ bs, v' ≠ .agg bs) (hnc : !ty.isConst = true) :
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
      obtain ⟨newBs, henc⟩ := evalCast_encodeVal prog.tags hszPos htoSv' hna hcastSv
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
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hna : ∀ bs, v' ≠ .agg bs) (hnc : !ty.isConst = true)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi) :
    iprop(Reads (LiveAt (prog := prog) b hi) ∧
      (lift (c99PointsTo prog.tags b off ty old?) ∗
        ▷ (lift (c99PointsTo prog.tags b off ty (some v')) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr ty val) k tysL env blks Q := by
  iintro H
  iapply wpA_store hcast hnf hna hnc (b := b) (off := off) (old? := old?) (v := v)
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
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hna : ∀ bs, v' ≠ .agg bs) (hnc : !ty.isConst = true)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi)
    (hhiSelf : hi ≤ off.toNat + sizeofTy prog.tags ty.unqual) :
    iprop(lift (c99PointsTo prog.tags b off ty old?) ∗
      ▷ (lift (c99PointsTo prog.tags b off ty (some v')) -∗
        wpA prog ext K c .skip k tysL env blks Q))
    ⊢ wpA prog ext K c (.store addr ty val) k tysL env blks Q := by
  iintro ⟨Hp, Hk⟩
  iapply wpA_store_ptr_live haddr hval hcast hnf hna hnc hlo hhi
  isplit
  · iapply reads_live_of_pointsTo hhiSelf $$ Hp
  · iframe

/-- `*addr = val` for pure pointer and value expressions. -/
theorem wpA_store_ptr {addr val : Expr} {ty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast ty v = some v')
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hna : ∀ bs, v' ≠ .agg bs) (hnc : !ty.isConst = true)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi) :
    iprop(lift (c99LivePtr (.ptr b off lo hi)) ∧
      (lift (c99PointsTo prog.tags b off ty old?) ∗
        ▷ (lift (c99PointsTo prog.tags b off ty (some v')) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr ty val) k tysL env blks Q := by
  iintro H
  iapply wpA_store_ptr_live haddr hval hcast hnf hna hnc hlo hhi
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
/-- `dst = calloc(nmemb, sz)`: splits into OOM (`dst = NULL`) and fresh zero-initialized block
`(bNew, nmemb * sz)` branches. -/
theorem wpA_calloc {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {nmemb sz : Nat} {kv nv : Int}
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hname : sym.name = "calloc") (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.int .u64 kv, .int .u64 nv].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hkv : kv = (nmemb : Int)) (hnv : nv = (sz : Int)) (htot : nmemb * sz < 2 ^ 63)
    (hdstNull : castLocal tysL dst .null = some .null)
    (hdstPtr : ∀ bNew, castLocal tysL dst (.ptr bNew 0 0 (nmemb * sz)) = some (.ptr bNew 0 0 (nmemb * sz))) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.int .u64 kv, .int .u64 nv]) ∧
      ▷ (wpA prog ext K c .skip k tysL (env.update dst .null) blks Q ∧
        (∀ bNew, lift (c99BlockOwned bNew .libcHeap (nmemb * sz)) -∗
          lift (c99ByteSlice bNew 0 (List.replicate (nmemb * sz) (some 0))) -∗
          wpA prog ext K c .skip k tysL (env.update dst (.ptr bNew 0 0 (nmemb * sz))) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  subst hkv hnv
  have hdst : ∀ rv h', (callocSummary (c99Logic (extRel ext))).post
      [.int .u64 nmemb, .int .u64 sz] rv h' → ∃ env', bindRet tysL env (some dst) rv = some env' := by
    intro rv h' hp
    dsimp only [callocSummary, c99Logic] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨bNew, rfl, _⟩
    · exact ⟨env.update dst .null, by simp [bindRet, hdstNull]⟩
    · simp only [Int.toNat_natCast]
      exact ⟨env.update dst (.ptr bNew 0 0 (nmemb * sz)), by simp [bindRet, hdstPtr]⟩
  iintro H
  iapply wpA_call_ext_emp (callocSummary (c99Logic (extRel ext))) hnfn
    (hname ▸ hAlloc.hCalloc) hlen hcast hdst ⟨⟨nmemb, sz, rfl, htot⟩, rfl⟩
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, Hk⟩
    iintro !> %rv %env' %hbr Hpost
    dsimp only [callocSummary, c99Logic]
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
          (c99BlockOwned bNew .libcHeap ((nmemb : Int).toNat * (sz : Int).toNat))
          (c99ByteSlice bNew 0 (List.replicate ((nmemb : Int).toNat * (sz : Int).toNat) (some 0)))) ⊢
          iprop(lift (c99BlockOwned bNew .libcHeap (nmemb * sz)) ∗
            lift (c99ByteSlice bNew 0 (List.replicate (nmemb * sz) (some 0)))) := by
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
/-- Shared core for disjoint-block `memcpy`/`memmove(dst, src, srcBs.length)`. -/
private theorem wpA_copy_disjoint_slice {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {bDst bSrc dlo dhi slo shi dsz ssz n : Nat} {offDst offSrc : Int}
    {dstBs srcBs : List (Option UInt8)} (M : Heaplet → Prop)
    (hnfn : prog.findFn? sym = none)
    (hExt : (c99Logic (extRel ext)).ExtValid sym.name
      (memcpySummary (c99Logic (extRel ext)) bDst bSrc dsz ssz offDst offSrc (dstBs.take srcBs.length) srcBs M))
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
  iapply wpA_call_ext S hnfn hExt hlen hcast hdst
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
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q :=
  wpA_copy_disjoint_slice M hnfn
    (hname ▸ hMem.hMemcpy bDst bSrc dsz ssz offDst offSrc (dstBs.take srcBs.length) srcBs M hM)
    hlen hcast hn hDstGe hSrc63 hoffDst hdlo hdhi hdsz hoffSrc hslo hshi hssz hret

open Logic.Interface.Libc in
/-- General disjoint-block `memmove(dst, src, srcBs.length)` into an arbitrary destination slice
`dstBs` at `offDst` with caller-supplied metadata `M`. -/
theorem wpA_memmove_disjoint_slice {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {bDst bSrc dlo dhi slo shi dsz ssz n : Nat} {offDst offSrc : Int}
    {dstBs srcBs : List (Option UInt8)} (M : Heaplet → Prop)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99WritableBlock bDst dsz h ∧ c99ReadableBlock bSrc ssz h)
    (hname : sym.name = "memmove") (hnfn : prog.findFn? sym = none)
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
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q :=
  wpA_copy_disjoint_slice M hnfn
    (hname ▸ hMem.hMemmoveDisjoint bDst bSrc dsz ssz offDst offSrc (dstBs.take srcBs.length) srcBs M hM)
    hlen hcast hn hDstGe hSrc63 hoffDst hdlo hdhi hdsz hoffSrc hslo hshi hssz hret

open Logic.Interface.Libc in
/-- Disjoint-block `memmove(dst, src, srcBs.length)` into an owned block `bDst` from a block
backed by any readable metadata `Msrc` (e.g. `c99BlockOwned`, `c99SharedBlock`, `c99ReadableBlock`). -/
theorem wpA_memmove_disjoint_owned {dst? : Option String} {callee : Expr} {args : List Expr}
    {sym : SymRef} {rty : CTy} {ptys : List CTy} {va : Bool}
    {bDst bSrc dlo dhi slo shi dsz ssz n : Nat} {dom : AllocDomain}
    {offDst offSrc : Int} {dstBs srcBs : List (Option UInt8)} (Msrc : Heaplet → Prop)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hMsrc : ∀ h, Msrc h → c99ReadableBlock bSrc ssz h)
    (hname : sym.name = "memmove") (hnfn : prog.findFn? sym = none)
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
       lift Msrc ∗ lift (c99ByteSlice bSrc offSrc srcBs) ∗
        ▷ (lift (c99BlockOwned bDst dom dsz) -∗
           lift (c99ByteSlice bDst offDst (srcBs ++ dstBs.drop n)) -∗
           lift Msrc -∗
           lift (c99ByteSlice bSrc offSrc srcBs) -∗
           wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  let M : Heaplet → Prop := @Logic.Interface.IProp.sep Heaplet _ (c99BlockOwned bDst dom dsz) Msrc
  have hM : ∀ h, M h → c99WritableBlock bDst dsz h ∧ c99ReadableBlock bSrc ssz h := by
    rintro _ ⟨h1, h2, hc, rfl, ho, hs⟩
    exact ⟨c99Writable_mono_left _ _ _ _ hc (c99BlockOwned_writable _ _ _ _ ho),
      c99Readable_mono_right _ _ _ _ hc (hMsrc _ hs)⟩
  iintro H
  iapply wpA_memmove_disjoint_slice M hMem hM hname hnfn hlen hcast hn hDstGe hSrc63
    hoffDst hdlo hdhi hdsz hoffSrc hslo hshi hssz hret
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Hown, Hdst, HsrcM, Hsrc, Hk⟩⟩
    isplitl [Hown HsrcM]
    · iapply (lift_sep _ _).mpr; iframe
    · isplitl [Hdst]; · iexact Hdst
      isplitl [Hsrc]; · iexact Hsrc
      iintro !> HM Hdst Hsrc
      icases (lift_sep _ _).mp $$ HM with ⟨Hown, HsrcM⟩
      iapply Hk $$ Hown Hdst HsrcM Hsrc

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

/-- Scaled pointer addition `base + idx` for any element type with positive size `esz`. -/
theorem evalA_ptrAdd_scaled {base idx : Expr} {elemTy : CTy} {b esz : Nat} {off iv newOff : Int}
    {lo hi : Nat} {k : IntKind}
    (hsz : sizeofTy prog.tags elemTy.unqual = esz) (hpos : 0 < esz)
    (heq : off + iv * (esz : Int) = newOff)
    (h0 : 0 ≤ newOff) (h63 : newOff < 2 ^ 63)
    (hlo : lo ≤ newOff.toNat) (hhi : newOff.toNat ≤ hi) :
    iprop((evalA (GF := GF) prog env base (.ptr b off lo hi) ∧
        evalA prog env idx (.int k iv)) ∧ Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.ptrAdd base elemTy idx) (.ptr b newOff lo hi) := by
  have hadd : Interface.PureEval.evalPtrAdd prog.tags (.ptr b off lo hi) elemTy iv =
      some (.ptr b newOff lo hi) := by
    have hsz' : sizeofTy prog.tags elemTy = esz := (sizeofTy_unqual prog.tags elemTy).symm.trans hsz
    simp only [Interface.PureEval.evalPtrAdd, hsz']
    have hmax : max (1 : Int) (esz : Int) = (esz : Int) := by omega
    rw [hmax, heq]
    simp [h0, hlo, hhi]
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

/-- Pointer relational comparison (`<`, `<=`, `>`, `>=`) between two pointers into the same live
block `b`. -/
theorem evalA_ptrRel_ptrs {op : BinOp} {l r : Expr} {ty : CTy}
    {b lo1 hi1 lo2 hi2 : Nat} {o1 o2 : Int}
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    iprop((evalA (GF := GF) prog env l (.ptr b o1 lo1 hi1) ∧
        evalA prog env r (.ptr b o2 lo2 hi2)) ∧
        Reads (LiveAt (prog := prog) b hi1))
    ⊢ evalA prog env (.binary op l r ty)
        (.int .i32 (match op with
          | .lt => if o1 < o2 then 1 else 0
          | .le => if o1 ≤ o2 then 1 else 0
          | .gt => if o1 > o2 then 1 else 0
          | _ => if o1 ≥ o2 then 1 else 0)) := by
  refine ((and_mono_left reads_and).trans reads_and).trans
    (reads_mono fun σ ⟨⟨hl, hr⟩, ⟨blk, hblk, _⟩⟩ loc addr hag haddr => ?_)
  obtain ⟨sv1, hev1, hto1⟩ := hl loc addr hag haddr
  obtain ⟨sv2, hev2, hto2⟩ := hr loc addr hag haddr
  obtain ⟨so1, sub1, rfl, hso1, _, _⟩ := toAbsVal_ptr hto1
  obtain ⟨so2, sub2, rfl, hso2, _, _⟩ := toAbsVal_ptr hto2
  rcases hop with rfl | rfl | rfl | rfl
  · by_cases h : o1 < o2 <;> refine ⟨.int .i32 (if o1 < o2 then 1 else 0), ?_, by simp [h]; decide⟩ <;>
      simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk, hso1, hso2, h, guard, Pure.pure]
  · by_cases h : o1 ≤ o2 <;> refine ⟨.int .i32 (if o1 ≤ o2 then 1 else 0), ?_, by simp [h]; decide⟩ <;>
      simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk, hso1, hso2, h, guard, Pure.pure]
  · by_cases h : o1 > o2 <;> refine ⟨.int .i32 (if o1 > o2 then 1 else 0), ?_, by simp [h]; decide⟩ <;>
      simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk, hso1, hso2, h, guard, Pure.pure]
  · by_cases h : o1 ≥ o2 <;> refine ⟨.int .i32 (if o1 ≥ o2 then 1 else 0), ?_, by simp [h]; decide⟩ <;>
      simp [Eval.evalExpr, hev1, hev2, Eval.evalPtrCmpWith, hblk, hso1, hso2, h, guard, Pure.pure]

/-- Pointer subtraction (`lhs - rhs`) between two live pointers into the same block & subobject. -/
theorem evalA_ptrDiff_ptrs {lhs rhs : Expr} {elemTy : CTy}
    {b lo hi : Nat} {o1 o2 : Int}
    (ho1 : 0 ≤ o1) (ho2 : 0 ≤ o2)
    (hlo1 : lo ≤ o1.toNat) (hhi1 : o1.toNat ≤ hi)
    (hlo2 : lo ≤ o2.toNat) (hhi2 : o2.toNat ≤ hi)
    (hdvd : (o1 - o2) % ((max 1 (sizeofTy prog.tags elemTy) : Nat) : Int) = 0)
    (hloR : -9223372036854775808 ≤ (o1 - o2) / ((max 1 (sizeofTy prog.tags elemTy) : Nat) : Int))
    (hhiR : (o1 - o2) / ((max 1 (sizeofTy prog.tags elemTy) : Nat) : Int) ≤ 9223372036854775807) :
    iprop((evalA (GF := GF) prog env lhs (.ptr b o1 lo hi) ∧
        evalA prog env rhs (.ptr b o2 lo hi)) ∧
      Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.ptrDiff lhs rhs elemTy)
        (.int .i64 ((o1 - o2) / ((max 1 (sizeofTy prog.tags elemTy) : Nat) : Int))) := by
  refine ((and_mono_left reads_and).trans reads_and).trans
    (reads_mono fun σ ⟨⟨hl, hr⟩, ⟨blk, hblk, hsz⟩⟩ loc addr hag haddr => ?_)
  obtain ⟨sv1, hev1, hto1⟩ := hl loc addr hag haddr
  obtain ⟨sv2, hev2, hto2⟩ := hr loc addr hag haddr
  obtain ⟨so1, sub1, rfl, hso1, hsub1Lo, hsub1Hi⟩ := toAbsVal_ptr hto1
  obtain ⟨so2, sub2, rfl, hso2, hsub2Lo, hsub2Hi⟩ := toAbsVal_ptr hto2
  have hsubEq : sub1 = sub2 := by
    cases sub1; cases sub2; simp_all
  subst hsubEq; subst hso1; subst hso2; subst hsub1Lo; subst hsub1Hi
  let q := (so1.toInt - so2.toInt) / ((max 1 (sizeofTy prog.tags elemTy) : Nat) : Int)
  have hguard : (0 ≤ so1.toInt && 0 ≤ so2.toInt &&
      decide (sub1.lo ≤ so1.toInt.toNat ∧ so1.toInt.toNat ≤ sub1.hi ∧
              sub1.lo ≤ so2.toInt.toNat ∧ so2.toInt.toNat ≤ sub1.hi ∧
              sub1.hi ≤ blk.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨ho1, ho2⟩, hlo1, hhi1, hlo2, hhi2, hsz⟩
  have hmax : (max (1 : Int) (sizeofTy prog.tags elemTy : Int)) = ((max 1 (sizeofTy prog.tags elemTy) : Nat) : Int) := by
    omega
  have heqMod : ((so1.toInt - so2.toInt) % ((max 1 (sizeofTy prog.tags elemTy) : Nat) : Int) == 0) = true :=
    beq_iff_eq.mpr hdvd
  have hof : Eval.ofIntExact .i64 q = some (Val.int .i64 (BitVec.ofInt IntKind.i64.bits q)) := by
    have hin : IntKind.i64.inRange q = true := by
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        ↓reduceIte, decide_eq_true_eq]; omega
    simp only [Eval.ofIntExact, hin, ↓reduceIte, ite_self]
  have htoQ : toAbsVal (Val.int .i64 (BitVec.ofInt IntKind.i64.bits q)) = some (AbsVal.int .i64 q) := by
    change some (AbsVal.int .i64 (BitVec.ofInt 64 q).toInt) = some (AbsVal.int .i64 q)
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨Val.int .i64 (BitVec.ofInt IntKind.i64.bits q), ?_, htoQ⟩
  simp only [Eval.evalExpr, hev1, hev2, hblk, beq_self_eq_true, Bool.and_self,
    bind, Option.bind, guard, Pure.pure, ↓reduceIte, hguard, hmax, heqMod]
  exact hof

/-- Byte-element pointer subtraction (`sizeofTy elemTy = 1`), yielding `o1 - o2` directly. -/
theorem evalA_ptrDiff_byte {lhs rhs : Expr} {elemTy : CTy}
    {b lo hi : Nat} {o1 o2 : Int}
    (hsz1 : sizeofTy prog.tags elemTy = 1)
    (ho1 : 0 ≤ o1) (ho2 : 0 ≤ o2)
    (hlo1 : lo ≤ o1.toNat) (hhi1 : o1.toNat ≤ hi)
    (hlo2 : lo ≤ o2.toNat) (hhi2 : o2.toNat ≤ hi)
    (hloR : -9223372036854775808 ≤ o1 - o2) (hhiR : o1 - o2 ≤ 9223372036854775807) :
    iprop((evalA (GF := GF) prog env lhs (.ptr b o1 lo hi) ∧
        evalA prog env rhs (.ptr b o2 lo hi)) ∧
      Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.ptrDiff lhs rhs elemTy) (.int .i64 (o1 - o2)) := by
  have hm : ((max 1 (sizeofTy prog.tags elemTy) : Nat) : Int) = 1 := by simp [hsz1]
  have h := evalA_ptrDiff_ptrs (GF := GF) (prog := prog) (env := env) (lhs := lhs) (rhs := rhs)
    (elemTy := elemTy) (b := b) ho1 ho2 hlo1 hhi1 hlo2 hhi2
    (by rw [hm]; omega) (by rw [hm]; omega) (by rw [hm]; omega)
  simpa only [hm, Int.ediv_one] using h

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

/-- Duplicate a `c99BlkSizeGe b hi` witness (idempotent `ofBlkInfo`). -/
theorem lift_blkSizeGe_dup {b hi : Nat} :
    lift (GF := GF) (c99BlkSizeGe b hi) ⊢
      iprop(lift (c99BlkSizeGe b hi) ∗ lift (c99BlkSizeGe b hi)) :=
  (lift_mono fun _ => by
    rintro ⟨bm, hge, rfl⟩
    have hc : Heaplet.compat (Heaplet.ofBlkInfo b bm) (Heaplet.ofBlkInfo b bm) :=
      ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
       fun _ => .inl rfl, fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
       ⟨fun _ => ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩,
        fun _ => ⟨.inl rfl, .inl rfl⟩, fun _ => .inr (.inr rfl)⟩⟩
    exact ⟨Heaplet.ofBlkInfo b bm, Heaplet.ofBlkInfo b bm,
      hc, (Heaplet.op_ofBlkInfo_self b bm).symm, ⟨bm, hge, rfl⟩, ⟨bm, hge, rfl⟩⟩).trans
    (lift_sep _ _).mp

/-- Weaken the size lower bound in `c99BlkSizeGe`. -/
theorem lift_blkSizeGe_mono {b hi hi' : Nat} (hle : hi' ≤ hi) :
    lift (GF := GF) (c99BlkSizeGe b hi) ⊢ lift (c99BlkSizeGe b hi') :=
  lift_mono fun _ ⟨bm, hge, heq⟩ => ⟨bm, Nat.le_trans hle hge, heq⟩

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

/-- Convert a concrete byte slice of an owned aligned block into an initialized `c99PointsTo`,
given a value decoded from `us.map MemByte.byte`. -/
theorem lift_byteSlice_concrete_to_pointsTo_owned_aligned {tags : TypeEnv} {b : Nat}
    {dom : AllocDomain} {sz al : Nat} {off : Int} {ty : CTy} {us : List UInt8}
    {sv : Val} {av : AbsVal}
    (hoff : 0 ≤ off) (hszPos : 0 < sizeofTy tags ty.unqual)
    (hlen : us.length = sizeofTy tags ty.unqual)
    (hhi : off.toNat + sizeofTy tags ty.unqual ≤ sz)
    (halDiv : alignofTy tags ty.unqual ∣ al)
    (hoffAl : off.toNat % alignofTy tags ty.unqual = 0)
    (hdec : decodeVal ty (us.map MemByte.byte) = some sv)
    (hto : toAbsVal sv = some av) :
    iprop(lift (GF := GF) (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b off (us.map some)))
    ⊢ iprop(lift (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99PointsTo tags b off ty (some av))) := by
  iintro ⟨Ho, Ha, Hbs⟩
  ihave Hcomb : lift (@Logic.Interface.IProp.sep Heaplet _
      (@Logic.Interface.IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlockAligned b al))
      (c99ByteSlice b off (us.map some))) $$ [Ho Ha Hbs]
  · iapply (lift_sep _ _).mpr
    isplitr [Hbs]
    · iapply (lift_sep _ _).mpr; iframe
    · iexact Hbs
  ihave Hout := lift_mono (c99ByteSlice_concrete_to_pointsTo_of_owned_aligned (tags := tags)
    hoff hszPos hlen hhi halDiv hoffAl hdec hto) $$ Hcomb
  icases (lift_sep _ _).mp $$ Hout with ⟨Hoa, Hpt⟩
  icases (lift_sep _ _).mp $$ Hoa with ⟨Ho, Ha⟩
  iframe

/-- Convert an 8-byte all-zero slice of an owned aligned block (e.g. from `calloc`) into a
`NULL`-initialized pointer/fnPtr `c99PointsTo`. -/
theorem lift_zeroSlice_to_pointsTo_null {tags : TypeEnv} {b : Nat} {dom : AllocDomain}
    {sz al : Nat} {off : Int} {ty : CTy}
    (hty : (∃ e, ty.unqual = .ptr e) ∨ (∃ r ps va, ty.unqual = .fnPtr r ps va))
    (hoff : 0 ≤ off) (hhi : off.toNat + 8 ≤ sz) (halDiv : 8 ∣ al) (hoffAl : off.toNat % 8 = 0) :
    iprop(lift (GF := GF) (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b off (List.replicate 8 (some 0))))
    ⊢ iprop(lift (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99PointsTo tags b off ty (some .null))) := by
  have hsz8 : sizeofTy tags ty.unqual = 8 := by rcases hty with ⟨e, h⟩ | ⟨r, ps, va, h⟩ <;> simp [h, sizeofTy]
  have hal8 : alignofTy tags ty.unqual = 8 := by rcases hty with ⟨e, h⟩ | ⟨r, ps, va, h⟩ <;> simp [h, alignofTy]
  have hdec : decodeVal ty ((List.replicate 8 (0 : UInt8)).map MemByte.byte) = some .null := by
    have hmap : (List.replicate 8 (0 : UInt8)).map MemByte.byte = Mem.encodeNull := rfl
    rw [hmap]
    rcases hty with ⟨e, hu⟩ | ⟨r, ps, va, hu⟩ <;> simp [decodeVal, hu, decodePtr_encodeNull]
  exact lift_byteSlice_concrete_to_pointsTo_owned_aligned (us := List.replicate 8 0)
    (sv := .null) (av := .null) hoff (by omega) (by simp [hsz8]) (by omega)
    (by rwa [hal8]) (by rwa [hal8]) hdec rfl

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

/-- Cast the base offset of a `c99ByteSlice` across an equality without rewriting other terms. -/
theorem lift_byteSlice_cast {b : Nat} {off1 off2 : Int} {bs : List (Option UInt8)}
    (h : off1 = off2) :
    lift (GF := GF) (c99ByteSlice b off1 bs) ⊢ lift (c99ByteSlice b off2 bs) := by
  subst h; exact .rfl

/-- Cast the byte list of a `c99ByteSlice` across an equality without rewriting other terms. -/
theorem lift_byteSlice_bs_cast {b : Nat} {off : Int} {bs1 bs2 : List (Option UInt8)}
    (h : bs1 = bs2) :
    lift (GF := GF) (c99ByteSlice b off bs1) ⊢ lift (c99ByteSlice b off bs2) := by
  subst h; exact .rfl

/-- Combine two individual `stackSlot`s into `stackRes [b1, b2]`. -/
theorem stackRes_pair {b1 b2 : Nat} :
    iprop(lift (GF := GF) (stackSlot b1) ∗ lift (stackSlot b2)) ⊢ stackRes [b1, b2] := by
  iintro ⟨Hs1, Hs2⟩
  ihave Hso2 : lift (stackOwned [b2]) $$ [Hs2]
  · iapply lift_mono (fun h hs => ?_) $$ Hs2
    have hc := Heaplet.compat_symm _ _ (Heaplet.compat_emp_left h)
    exact ⟨h, Heaplet.empty, hc, ((Heaplet.op_comm h Heaplet.empty hc).trans (Heaplet.op_emp_left h)).symm, hs, rfl⟩
  iapply stackRes_of; iapply lift_stackOwned_cons; iframe

/-- Combine two owned stack blocks and their full byte slices directly into `stackRes [b1, b2]`. -/
theorem stackRes_pair_bytes {b1 sz1 b2 sz2 : Nat} {bs1 bs2 : List (Option UInt8)}
    (h1 : bs1.length = sz1) (h2 : bs2.length = sz2) :
    iprop((lift (GF := GF) (c99BlockOwned b1 .stack sz1) ∗ lift (c99ByteSlice b1 0 bs1)) ∗
      (lift (c99BlockOwned b2 .stack sz2) ∗ lift (c99ByteSlice b2 0 bs2))) ⊢ stackRes [b1, b2] := by
  iintro ⟨⟨Ho1, Hb1⟩, ⟨Ho2, Hb2⟩⟩
  iapply stackRes_pair
  isplitl [Ho1 Hb1]
  · iapply lift_stackSlot_of_owned_bytes h1; iframe
  · iapply lift_stackSlot_of_owned_bytes h2; iframe

/-- Split concrete bytes of a 16-byte 2-field struct (8 + 8 bytes) into two concrete `fieldPt`s. -/
theorem struct2_concrete_of_bytes {tags : TypeEnv} {b al : Nat} {dom : AllocDomain}
    {tag f0 f1 : String} {ty0 ty1 : CTy} {u0 u1 : List UInt8} {sv0 sv1 : Val} {v0 v1 : AbsVal}
    (hfl0 : FieldOk tags 0 0 16 tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 16 tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = 8) (hsz1 : sizeofTy tags ty1.unqual = 8)
    (hal0 : alignofTy tags ty0.unqual ∣ al) (hal1 : alignofTy tags ty1.unqual ∣ al)
    (ho1 : alignofTy tags ty1.unqual ∣ 8)
    (hu0 : u0.length = 8) (hu1 : u1.length = 8)
    (hd0 : decodeVal ty0 (u0.map MemByte.byte) = some sv0) (ht0 : toAbsVal sv0 = some v0)
    (hd1 : decodeVal ty1 (u1.map MemByte.byte) = some sv1) (ht1 : toAbsVal sv1 = some v1) :
    iprop(lift (GF := GF) (c99BlockOwned b dom 16) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b 0 (u0.map some ++ u1.map some)))
    ⊢ iprop(lift (c99BlockOwned b dom 16) ∗ lift (c99BlockAligned b al) ∗
        fieldPt tags b 0 0 16 tag f0 ty0 (some v0) ∗
        fieldPt tags b 0 0 16 tag f1 ty1 (some v1)) := by
  iintro ⟨Ho, Ha, Htb⟩
  icases (lift_byteSlice_split b 0 (u0.map some) (u1.map some)).mp $$ Htb with ⟨Hb0, Hb1⟩
  ihave Hb0 := lift_byteSlice_cast (off2 := ((Int.toNat 0 + 0 : Nat) : Int)) (by decide) $$ Hb0
  ihave Hb1 := lift_byteSlice_cast (off2 := ((Int.toNat 0 + 8 : Nat) : Int)) (by simp [hu0]) $$ Hb1
  icases fieldPt_of_byteSlice_concrete_owned_aligned hfl0 (by omega) (by omega)
    (Nat.le_refl _) hal0 (by simp) hd0 ht0 $$ [$Ho $Ha $Hb0] with ⟨Ho, Ha, Hf0⟩
  icases fieldPt_of_byteSlice_concrete_owned_aligned hfl1 (by omega) (by omega)
    (Nat.le_refl _) hal1 (by simpa using Nat.mod_eq_zero_of_dvd ho1) hd1 ht1 $$ [$Ho $Ha $Hb1] with ⟨Ho, Ha, Hf1⟩
  iframe

/-- Reassemble a stack-owned 16-byte 2-field struct (8 + 8 bytes) directly into `stackRes [b]`. -/
theorem struct2_to_stackRes {tags : TypeEnv} {b : Nat} {tag f0 f1 : String} {ty0 ty1 : CTy}
    {v0? v1? : Option AbsVal}
    (hfl0 : FieldOk tags 0 0 16 tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 16 tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = 8) (hsz1 : sizeofTy tags ty1.unqual = 8) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack 16) ∗
        fieldPt tags b 0 0 16 tag f0 ty0 v0? ∗ fieldPt tags b 0 0 16 tag f1 ty1 v1?)
    ⊢ stackRes [b] := by
  iintro ⟨Ho, Hf0, Hf1⟩
  ihave Hbs := struct2_to_byteSlice hfl0 hfl1 hsz0 hsz1 $$ [$Hf0 $Hf1]
  iapply stackRes_singleton (b := b) (sz := 16) (bs := List.replicate 16 none) (by decide); iframe

/-- Split an uninitialized 16-byte padded struct (8 + 4 + 4 pad, e.g. `struct curltime`)
into `c99BlkSizeGe`, two `fieldPt`s, and a 4-byte padding slice. -/
theorem struct2_pad4_of_alloc {tags : TypeEnv} {b al : Nat} {dom : AllocDomain}
    {tag f0 f1 : String} {ty0 ty1 : CTy}
    (hfl0 : FieldOk tags 0 0 16 tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 16 tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = 8) (hsz1 : sizeofTy tags ty1.unqual = 4)
    (hal0 : alignofTy tags ty0.unqual ∣ al) (hal1 : alignofTy tags ty1.unqual ∣ al)
    (ho1 : alignofTy tags ty1.unqual ∣ 8) :
    iprop(lift (GF := GF) (c99BlockOwned b dom 16) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b 0 (List.replicate 16 none)))
    ⊢ iprop(lift (c99BlockOwned b dom 16) ∗ lift (c99BlockAligned b al) ∗
        lift (c99BlkSizeGe b 16) ∗
        fieldPt tags b 0 0 16 tag f0 ty0 none ∗
        fieldPt tags b 0 0 16 tag f1 ty1 none ∗
        lift (c99ByteSlice b 12 (List.replicate 4 none))) := by
  iintro ⟨Ho, Ha, Hbs⟩
  icases lift_blockOwned_dup_blkSizeGe b dom 16 16 (Nat.le_refl _) $$ Ho with ⟨Ho, Hge⟩
  ihave Hbs := lift_byteSlice_bs_cast
    (bs2 := List.replicate 8 none ++ List.replicate 8 none) (by decide) $$ Hbs
  icases (lift_byteSlice_split b 0 (List.replicate 8 none) (List.replicate 8 none)).mp $$ Hbs with ⟨Hb0, Hb12⟩
  ihave Hb12 := lift_byteSlice_cast (off2 := (8 : Int)) (by decide) $$ Hb12
  ihave Hb12 := lift_byteSlice_bs_cast
    (bs2 := List.replicate 4 none ++ List.replicate 4 none) (by decide) $$ Hb12
  icases (lift_byteSlice_split b 8 (List.replicate 4 none) (List.replicate 4 none)).mp $$ Hb12 with ⟨Hb1, Hb2⟩
  ihave Hb2 := lift_byteSlice_cast (off2 := (12 : Int)) (by decide) $$ Hb2
  have hTo0 := fieldPt_of_byteSlice_owned_aligned (GF := GF) (tags := tags) (b := b) (dom := dom) (sz := 16) (al := al)
    hfl0 (by omega) (Nat.le_refl _) hal0 (by simp)
  have hTo1 := fieldPt_of_byteSlice_owned_aligned (GF := GF) (tags := tags) (b := b) (dom := dom) (sz := 16) (al := al)
    hfl1 (by omega) (Nat.le_refl _) hal1 (by simpa using Nat.mod_eq_zero_of_dvd ho1)
  simp only [hsz0, hsz1, Int.toNat_zero, Nat.zero_add, Int.ofNat_zero] at hTo0 hTo1
  icases hTo0 $$ [$Ho $Ha $Hb0] with ⟨Ho, Ha, Hf0⟩
  icases hTo1 $$ [$Ho $Ha $Hb1] with ⟨Ho, Ha, Hf1⟩
  iframe

/-- Split concrete bytes of a 16-byte padded struct (8 + 4 + 4 pad) into `c99BlkSizeGe`,
two concrete `fieldPt`s, and the 4-byte padding slice. -/
theorem struct2_pad4_concrete_of_bytes {tags : TypeEnv} {b al : Nat} {dom : AllocDomain}
    {tag f0 f1 : String} {ty0 ty1 : CTy} {u0 u1 : List UInt8} {pad : List (Option UInt8)}
    {sv0 sv1 : Val} {v0 v1 : AbsVal}
    (hfl0 : FieldOk tags 0 0 16 tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 16 tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = 8) (hsz1 : sizeofTy tags ty1.unqual = 4)
    (hal0 : alignofTy tags ty0.unqual ∣ al) (hal1 : alignofTy tags ty1.unqual ∣ al)
    (ho1 : alignofTy tags ty1.unqual ∣ 8)
    (hu0 : u0.length = 8) (hu1 : u1.length = 4)
    (hd0 : decodeVal ty0 (u0.map MemByte.byte) = some sv0) (ht0 : toAbsVal sv0 = some v0)
    (hd1 : decodeVal ty1 (u1.map MemByte.byte) = some sv1) (ht1 : toAbsVal sv1 = some v1) :
    iprop(lift (GF := GF) (c99BlockOwned b dom 16) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b 0 (u0.map some ++ u1.map some ++ pad)))
    ⊢ iprop(lift (c99BlockOwned b dom 16) ∗ lift (c99BlockAligned b al) ∗
        lift (c99BlkSizeGe b 16) ∗
        fieldPt tags b 0 0 16 tag f0 ty0 (some v0) ∗
        fieldPt tags b 0 0 16 tag f1 ty1 (some v1) ∗
        lift (c99ByteSlice b 12 pad)) := by
  iintro ⟨Ho, Ha, Hbs⟩
  icases lift_blockOwned_dup_blkSizeGe b dom 16 16 (Nat.le_refl _) $$ Ho with ⟨Ho, Hge⟩
  icases (lift_byteSlice_split b 0 (u0.map some ++ u1.map some) pad).mp $$ Hbs with ⟨Hb01, Hb2⟩
  icases (lift_byteSlice_split b 0 (u0.map some) (u1.map some)).mp $$ Hb01 with ⟨Hb0, Hb1⟩
  ihave Hb0 := lift_byteSlice_cast (off2 := ((Int.toNat 0 + 0 : Nat) : Int)) (by decide) $$ Hb0
  ihave Hb1 := lift_byteSlice_cast (off2 := ((Int.toNat 0 + 8 : Nat) : Int)) (by simp [hu0]) $$ Hb1
  ihave Hb2 := lift_byteSlice_cast (off2 := (12 : Int)) (by simp [hu0, hu1]) $$ Hb2
  icases fieldPt_of_byteSlice_concrete_owned_aligned hfl0 (by omega) (by omega)
    (Nat.le_refl _) hal0 (by simp) hd0 ht0 $$ [$Ho $Ha $Hb0] with ⟨Ho, Ha, Hf0⟩
  icases fieldPt_of_byteSlice_concrete_owned_aligned hfl1 (by omega) (by omega)
    (Nat.le_refl _) hal1 (by simpa using Nat.mod_eq_zero_of_dvd ho1) hd1 ht1 $$ [$Ho $Ha $Hb1] with ⟨Ho, Ha, Hf1⟩
  iframe

/-- Reassemble a stack-owned 16-byte padded struct (8 + 4 + 4 pad) into `lift (stackSlot b)`. -/
theorem struct2_pad4_to_stackSlot {tags : TypeEnv} {b : Nat} {tag f0 f1 : String} {ty0 ty1 : CTy}
    {v0? v1? : Option AbsVal} {pad : List (Option UInt8)}
    (hfl0 : FieldOk tags 0 0 16 tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 16 tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = 8) (hsz1 : sizeofTy tags ty1.unqual = 4)
    (hpad : pad.length = 4) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack 16) ∗
        fieldPt tags b 0 0 16 tag f0 ty0 v0? ∗
        fieldPt tags b 0 0 16 tag f1 ty1 v1? ∗
        lift (c99ByteSlice b 12 pad))
    ⊢ lift (stackSlot b) := by
  iintro ⟨Ho, Hf0, Hf1, Hp⟩
  ihave Hb0 := fieldPt_to_byteSlice hfl0 $$ Hf0
  ihave Hb1 := fieldPt_to_byteSlice hfl1 $$ Hf1
  ihave Hb0 := lift_byteSlice_cast (off2 := (0 : Int)) (by simp) $$ Hb0
  ihave Hb1 := lift_byteSlice_cast
    (off2 := (0 : Int) + (List.replicate (sizeofTy tags ty0.unqual) (none : Option UInt8)).length)
    (by simp [hsz0]) $$ Hb1
  icases (lift_byteSlice_split b 0 _ _).mpr $$ [$Hb0 $Hb1] with Hb01
  ihave Hp := lift_byteSlice_cast
    (off2 := (0 : Int) + (List.replicate (sizeofTy tags ty0.unqual) (none : Option UInt8) ++
      List.replicate (sizeofTy tags ty1.unqual) (none : Option UInt8)).length)
    (by simp [hsz0, hsz1]) $$ Hp
  icases (lift_byteSlice_split b 0 _ pad).mpr $$ [$Hb01 $Hp] with Hbs
  have hLen16 : (List.replicate (sizeofTy tags ty0.unqual) (none : Option UInt8) ++
      List.replicate (sizeofTy tags ty1.unqual) (none : Option UInt8) ++ pad).length = 16 := by
    simp [hsz0, hsz1, hpad]
  iapply lift_stackSlot_of_owned_bytes hLen16; iframe

/-- Split an uninitialized struct of size `sz = s0 + s1 + pad` into `c99BlkSizeGe b sz`,
two prefix `fieldPt`s at offsets `0` and `s0`, and the trailing `pad`-byte slice. -/
theorem struct2_prefix_of_alloc {tags : TypeEnv} {b sz s0 s1 pad al : Nat} {dom : AllocDomain}
    {tag f0 f1 : String} {ty0 ty1 : CTy}
    (hfl0 : FieldOk tags 0 0 sz tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 sz tag f1 ty1 { name := f1, offset := s0, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = s0) (hsz1 : sizeofTy tags ty1.unqual = s1)
    (hs0 : 0 < s0) (hs1 : 0 < s1) (hsum : s0 + s1 + pad = sz)
    (hal0 : alignofTy tags ty0.unqual ∣ al) (hal1 : alignofTy tags ty1.unqual ∣ al)
    (ho1 : alignofTy tags ty1.unqual ∣ s0) :
    iprop(lift (GF := GF) (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b 0 (List.replicate sz none)))
    ⊢ iprop(lift (GF := GF) (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99BlkSizeGe b sz) ∗
        fieldPt tags b 0 0 sz tag f0 ty0 none ∗
        fieldPt tags b 0 0 sz tag f1 ty1 none ∗
        lift (c99ByteSlice b ((s0 + s1 : Nat) : Int) (List.replicate pad none))) := by
  have hrepAdd : ∀ a c, List.replicate (a + c) (none : Option UInt8) =
      List.replicate a none ++ List.replicate c none := fun a c => by
    induction a with
    | zero => simp
    | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl
  iintro ⟨Ho, Ha, Hbs⟩
  icases lift_blockOwned_dup_blkSizeGe b dom sz sz (Nat.le_refl _) $$ Ho with ⟨Ho, Hge⟩
  have hrep1 : List.replicate sz (none : Option UInt8) =
      List.replicate s0 none ++ List.replicate (s1 + pad) none := by
    rw [← hrepAdd]; congr 1; omega
  have hrep2 : List.replicate (s1 + pad) (none : Option UInt8) =
      List.replicate s1 none ++ List.replicate pad none := hrepAdd s1 pad
  ihave Hbs := lift_byteSlice_bs_cast hrep1 $$ Hbs
  icases (lift_byteSlice_split b 0 (List.replicate s0 none) (List.replicate (s1 + pad) none)).mp $$ Hbs with ⟨Hb0, Hb12⟩
  ihave Hb12 := lift_byteSlice_cast (off2 := (s0 : Int)) (by simp) $$ Hb12
  ihave Hb12 := lift_byteSlice_bs_cast hrep2 $$ Hb12
  icases (lift_byteSlice_split b (s0 : Int) (List.replicate s1 none) (List.replicate pad none)).mp $$ Hb12 with ⟨Hb1, Hb2⟩
  ihave Hb2 := lift_byteSlice_cast (off2 := ((s0 + s1 : Nat) : Int)) (by simp) $$ Hb2
  have hTo0 := fieldPt_of_byteSlice_owned_aligned (GF := GF) (tags := tags) (b := b) (dom := dom) (sz := sz) (al := al)
    hfl0 (by omega) (Nat.le_refl _) hal0 (by simp)
  have hTo1 := fieldPt_of_byteSlice_owned_aligned (GF := GF) (tags := tags) (b := b) (dom := dom) (sz := sz) (al := al)
    hfl1 (by omega) (Nat.le_refl _) hal1 (by simpa using Nat.mod_eq_zero_of_dvd ho1)
  simp only [hsz0, hsz1, Int.toNat_zero, Nat.zero_add, Int.ofNat_zero] at hTo0 hTo1
  icases hTo0 $$ [$Ho $Ha $Hb0] with ⟨Ho, Ha, Hf0⟩
  icases hTo1 $$ [$Ho $Ha $Hb1] with ⟨Ho, Ha, Hf1⟩
  iframe

/-- Reassemble a stack-owned struct of size `sz = s0 + s1 + pad` from its two prefix `fieldPt`s
and trailing `pad`-byte slice directly into `stackRes [b]`. -/
theorem struct2_prefix_to_stackRes {tags : TypeEnv} {b sz s0 s1 : Nat}
    {tag f0 f1 : String} {ty0 ty1 : CTy} {v0? v1? : Option AbsVal} {tail : List (Option UInt8)}
    (hfl0 : FieldOk tags 0 0 sz tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hfl1 : FieldOk tags 0 0 sz tag f1 ty1 { name := f1, offset := s0, ty := ty1 })
    (hsz0 : sizeofTy tags ty0.unqual = s0) (hsz1 : sizeofTy tags ty1.unqual = s1)
    (hsum : s0 + s1 + tail.length = sz) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack sz) ∗
        fieldPt tags b 0 0 sz tag f0 ty0 v0? ∗
        fieldPt tags b 0 0 sz tag f1 ty1 v1? ∗
        lift (c99ByteSlice b ((s0 + s1 : Nat) : Int) tail))
    ⊢ stackRes [b] := by
  iintro ⟨Ho, Hf0, Hf1, Ht⟩
  ihave Hb0 := fieldPt_to_byteSlice hfl0 $$ Hf0
  ihave Hb1 := fieldPt_to_byteSlice hfl1 $$ Hf1
  ihave Hb0 := lift_byteSlice_cast (off2 := (0 : Int)) (by simp) $$ Hb0
  ihave Hb1 := lift_byteSlice_cast
    (off2 := (0 : Int) + (List.replicate (sizeofTy tags ty0.unqual) (none : Option UInt8)).length)
    (by simp [hsz0]) $$ Hb1
  icases (lift_byteSlice_split b 0 _ _).mpr $$ [$Hb0 $Hb1] with Hb01
  ihave Ht := lift_byteSlice_cast
    (off2 := (0 : Int) + (List.replicate (sizeofTy tags ty0.unqual) (none : Option UInt8) ++
      List.replicate (sizeofTy tags ty1.unqual) (none : Option UInt8)).length)
    (by simp [hsz0, hsz1]) $$ Ht
  icases (lift_byteSlice_split b 0 _ tail).mpr $$ [$Hb01 $Ht] with Hbs
  have hLen : (List.replicate (sizeofTy tags ty0.unqual) (none : Option UInt8) ++
      List.replicate (sizeofTy tags ty1.unqual) (none : Option UInt8) ++ tail).length = sz := by
    simp [hsz0, hsz1]; omega
  iapply stackRes_singleton (b := b) (sz := sz) hLen; iframe

/-! ## Bitfield points-to and weakest preconditions -/

/-- Layout and subobject-bounds certificate for a struct bitfield. -/
def BitfieldOk (tags : TypeEnv) (off : Int) (lo hi : Nat) (tag fld : String) (bs bw : Nat)
    (fty : CTy) (fl : FieldLayout) : Prop :=
  fieldLayout? tags tag fld = some fl ∧ fl.bitOffset? = some (bs, bw) ∧
    0 < bw ∧ bw ≤ 64 ∧ fl.ty = fty ∧ 0 ≤ off ∧
    lo ≤ off.toNat + fl.offset ∧ off.toNat + fl.offset + (bs + bw + 7) / 8 ≤ hi

/-- Heaplet predicate for bitfield `fld` (`(bs, bw)` bits of type `fty`) of `struct tag` at
`(b, off)` with bounds `lo..hi`. Backed by `c99RawBytes` (`ofBytesOnly`) so it composes freely
with `c99BlockOwned`, `c99WritableBlock`, `c99LivePtr`, and sibling `fieldPt`s. -/
def c99Bitfield (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (tag fld : String)
    (bs bw : Nat) (fty : CTy) (v? : Option AbsVal) : Logic.Interface.IProp Heaplet :=
  fun h => ∃ (fl : FieldLayout) (raw : List MemByte),
    BitfieldOk tags off lo hi tag fld bs bw fty fl ∧
    raw.length = (bs + bw + 7) / 8 ∧
    (match v? with
     | none => True
     | some v => ∃ sv, decodeBitfieldRaw fl raw = some sv ∧ toAbsVal sv = some v) ∧
    c99RawBytes b ((off.toNat + fl.offset : Nat) : Int) raw h

/-- Iris points-to assertion for a struct bitfield. -/
def bitfieldPt (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (tag fld : String)
    (bs bw : Nat) (fty : CTy) (v? : Option AbsVal) : IProp GF :=
  lift (c99Bitfield tags b off lo hi tag fld bs bw fty v?)

/-- Convert an uninitialized byte slice into an uninitialized `bitfieldPt`. -/
theorem bitfieldPt_of_byteSlice {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat}
    {tag fld : String} {bs bw : Nat} {fty : CTy} {fl : FieldLayout}
    (hfl : BitfieldOk tags off lo hi tag fld bs bw fty fl) :
    lift (GF := GF) (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int)
        (List.replicate ((bs + bw + 7) / 8) none))
    ⊢ bitfieldPt tags b off lo hi tag fld bs bw fty none :=
  lift_mono fun _ hbs => by
    obtain ⟨raw, hm, hraw⟩ := c99RawBytes_of_byteSlice _ _ _ _ hbs
    exact ⟨fl, raw, hfl, by simpa using hm.1, trivial, hraw⟩

/-- Convert any `bitfieldPt` back to an uninitialized `c99ByteSlice` (for `free` / `freeStack`). -/
theorem bitfieldPt_to_byteSlice {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat}
    {tag fld : String} {bs bw : Nat} {fty : CTy} {v? : Option AbsVal} {fl : FieldLayout}
    (hfl : BitfieldOk tags off lo hi tag fld bs bw fty fl) :
    bitfieldPt (GF := GF) tags b off lo hi tag fld bs bw fty v?
    ⊢ lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int)
        (List.replicate ((bs + bw + 7) / 8) none)) :=
  lift_mono fun _ ⟨fl', raw, hfl', hlen, _, hraw⟩ => by
    obtain rfl : fl' = fl := Option.some.inj (hfl'.1.symm.trans hfl.1)
    rw [← hlen]
    exact c99RawBytes_to_byteSlice_none _ _ _ _ hraw

/-- Convert a concrete `c99ByteSlice` into an initialized `bitfieldPt`. -/
theorem bitfieldPt_of_byteSlice_concrete {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat}
    {tag fld : String} {bs bw : Nat} {fty : CTy} {fl : FieldLayout} {us : List UInt8}
    (hfl : BitfieldOk tags off lo hi tag fld bs bw fty fl)
    (hlen : us.length = (bs + bw + 7) / 8)
    (hty : fty.unqual = .bool ∨ ∃ ik, fty.unqual = .int ik) :
    lift (GF := GF) (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us.map some))
    ⊢ iprop(∃ v, bitfieldPt tags b off lo hi tag fld bs bw fty (some v)) := by
  obtain ⟨sv, av, hdec, hto⟩ := decodeBitfieldRaw_concrete hfl.2.1 hfl.2.2.1 hfl.2.2.2.1
    (by rw [hfl.2.2.2.2.1]; exact hty)
  iintro Hbs
  iexists av
  unfold bitfieldPt
  iapply lift_mono (fun _ ⟨hoff, raw, hm, hrfl⟩ => by
    have hrawEq : raw = us.map MemByte.byte := bytesMatch_map_some_eq hm
    subst hrawEq
    exact ⟨fl, us.map MemByte.byte, hfl, by simpa using hlen, ⟨sv, hdec, hto⟩, hoff, hrfl⟩) $$ Hbs

/-- Non-consuming state predicate witnessing a readable bitfield at `(b, off)`. -/
def ReadsBitfield {prog : Program} (b : Nat) (off : Int) (lo hi : Nat) (tag fld : String)
    (bs bw : Nat) (fty : CTy) (v : AbsVal) (σ : CState prog) : Prop :=
  ∃ fl raw sv, BitfieldOk prog.tags off lo hi tag fld bs bw fty fl ∧
    raw.length = (bs + bw + 7) / 8 ∧ decodeBitfieldRaw fl raw = some sv ∧ toAbsVal sv = some v ∧
    ∃ F, Heaplet.Holds σ.g σ.m (Heaplet.op (Heaplet.ofBytesOnly b (off.toNat + fl.offset) raw) F)

theorem reads_bitfieldPt {b : Nat} {off : Int} {lo hi : Nat} {tag fld : String}
    {bs bw : Nat} {fty : CTy} {v : AbsVal} :
    bitfieldPt (GF := GF) prog.tags b off lo hi tag fld bs bw fty (some v)
    ⊢ Reads (prog := prog) (ReadsBitfield b off lo hi tag fld bs bw fty v) :=
  reads_lift fun _ _ F ⟨fl, raw, hfl, hlen, ⟨sv, hdec, hto⟩, _, hrfl⟩ hop => by
    subst hrfl
    rw [Int.toNat_natCast] at hop
    exact ⟨fl, raw, sv, hfl, hlen, hdec, hto, F, hop.2.1⟩

/-- Non-consuming read of a `bitfieldPt` backed by `Reads (LiveAt b hi)`. -/
theorem wpA_loadBitfield_live {dst : String} {base : Expr} {tag fld : String}
    {bs bw : Nat} {fty : CTy} {b : Nat} {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hc : castLocal tysL dst v = some v') :
    iprop((Reads (LiveAt (prog := prog) b hi) ∧
        bitfieldPt prog.tags b off lo hi tag fld bs bw fty (some v)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.loadBitfield dst base tag fld) k tysL env blks Q := by
  iintro H
  iapply wpA_read (s := .loadBitfield dst base tag fld) (k := k)
    (fun σ => LiveAt (prog := prog) b hi σ ∧
      ReadsBitfield (prog := prog) b off lo hi tag fld bs bw fty v σ)
    (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update dst v') (by
      intro o σ ⟨⟨blk, hblk, hsz⟩, fl, raw, sv, hfl, hlen, hdec, hto, F, hholds⟩ loc addr' tys sblks hl K' rest
      obtain ⟨svB, hevB, htoB⟩ := pureEval_sound (prog := prog) (addrLocals := addr')
        (globals := σ.g) (m := σ.m) hl.vals hbase
      obtain ⟨so, sub, rfl, hso, hloSub, hhiSub⟩ := toAbsVal_ptr htoB
      subst hso hloSub hhiSub
      have hrd : σ.m.readBitfield b so sub fl = some sv :=
        readBitfield_of_rawBytes hblk hholds ⟨Int.natCast_nonneg _, by rw [Int.toNat_natCast]⟩
          hfl.2.1 hfl.2.2.1 hfl.2.2.2.1 hfl.2.2.2.2.2.1 hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2
          hsz hlen hdec
      obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys hto hc
      exact ⟨.skip, k, loc.insert dst sv', env.update dst v',
        stepStmt_loadBitfield_ok hevB hfl.1 hrd hset,
        ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩, rfl, rfl, rfl⟩)
  isplit
  · iapply reads_and
    isplit
    · icases H with ⟨⟨Hl, -⟩, -⟩; iexact Hl
    · icases H with ⟨⟨-, Hbf⟩, -⟩; iapply reads_bitfieldPt $$ Hbf
  · icases H with ⟨-, Hk⟩
    iintro !> %s' %k' %env' ⟨%rfl, %rfl, %rfl⟩
    iexact Hk

/-- Non-consuming read of a `bitfieldPt` backed by `c99LivePtr`. -/
theorem wpA_loadBitfield {dst : String} {base : Expr} {tag fld : String}
    {bs bw : Nat} {fty : CTy} {b : Nat} {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hc : castLocal tysL dst v = some v') :
    iprop((lift (c99LivePtr (.ptr b off lo hi)) ∧
        bitfieldPt prog.tags b off lo hi tag fld bs bw fty (some v)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.loadBitfield dst base tag fld) k tysL env blks Q := by
  iintro H
  iapply wpA_loadBitfield_live hbase hc
  isplit
  · isplit
    · icases H with ⟨⟨Hl, -⟩, -⟩; iapply reads_live $$ Hl
    · icases H with ⟨⟨-, Hbf⟩, -⟩; iexact Hbf
  · icases H with ⟨-, Hk⟩; iexact Hk

/-- Upward-closed writable-block certificate (`hi ≤ blk.size ∧ blk.perm = .rw ∧ blk.roRanges = []`). -/
def WritableGeAt {prog : Program} (b hi : Nat) (σ : CState prog) : Prop :=
  ∃ blk, σ.m.blocks b = some blk ∧ hi ≤ blk.size ∧ blk.perm = .rw ∧ blk.roRanges = []

theorem reads_writableGe_of_writable {b sz hi : Nat} (hle : hi ≤ sz) :
    Reads (GF := GF) (prog := prog) (WritableAt b sz) ⊢ Reads (prog := prog) (WritableGeAt b hi) :=
  reads_mono fun _ ⟨blk, hblk, hsz, hrw, hro⟩ => ⟨blk, hblk, by omega, hrw, hro⟩

theorem reads_writableGe_of_pointsTo_blkSizeGe_le {tags : TypeEnv} {b : Nat} {off : Int} {hi0 hi : Nat}
    {ty : CTy} {v? : Option AbsVal} (hnc : !ty.isConst = true) (hle : hi ≤ hi0) :
    iprop(lift (GF := GF) (c99PointsTo tags b off ty v?) ∗ lift (c99BlkSizeGe b hi0)) ⊢
      Reads (prog := prog) (WritableGeAt b hi) := by
  refine (lift_sep _ _).mpr.trans (reads_lift fun σ _ F hsep hop => ?_)
  obtain ⟨h1, h2, hc, rfl, hp, hge⟩ := hsep
  obtain ⟨blk, hblk, hsz⟩ := holds_liveAt_of_c99PointsTo_blkSizeGe hop.2.1 hc hop.1 hp hge
  rcases hp with ⟨_, _, bm, bs, _, _, _, hrw, _, rfl⟩
  have hh : Heaplet.Holds σ.g σ.m (Heaplet.op (Heaplet.op (Heaplet.ofBytes b off.toNat bs bm) h2) F) := hop.2.1
  rw [Heaplet.op_assoc _ _ _ hc hop.1] at hh
  have ⟨_, hblkProps⟩ := hh.2.2.2.2.2.2.2.2 b bm (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBytes])
  obtain ⟨_, _, hpermEq, _, hroEq⟩ := hblkProps blk hblk
  obtain ⟨hperm, hro⟩ := hrw hnc
  exact ⟨blk, hblk, by omega, hpermEq.trans hperm, hroEq.trans hro⟩

theorem reads_writableGe_of_fieldPt_blkSizeGe_le {tags : TypeEnv} {b : Nat} {off : Int} {lo hiF hi0 hi : Nat}
    {tag fld : String} {fty : CTy} {v? : Option AbsVal} (hnc : !fty.isConst = true) (hle : hi ≤ hi0) :
    iprop(fieldPt (GF := GF) tags b off lo hiF tag fld fty v? ∗ lift (c99BlkSizeGe b hi0)) ⊢
      Reads (prog := prog) (WritableGeAt b hi) := by
  unfold fieldPt
  iintro ⟨⟨%fl, _, Hpt⟩, Hge⟩
  iapply reads_writableGe_of_pointsTo_blkSizeGe_le hnc hle; iframe

/-- Write a 1-bit unsigned bitfield backed by `WritableGeAt b hi` (compatible with both
`c99BlockOwned` and `c99BlkSizeGe` + `fieldPt`). -/
theorem wpA_storeBitfield_u1_ge {base val : Expr} {tag fld : String} {bs : Nat} {fty : CTy}
    {ik : IntKind} {b : Nat} {off : Int} {lo hi : Nat} {old? : Option AbsVal} {v : AbsVal} {iv : Int}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast fty v = some (.int ik iv))
    (hbs : bs < 8) (hty : fty.unqual = .int ik) (hu : ik.signed = false)
    (hnc : !fty.isConst = true) (hiv0 : 0 ≤ iv) (hiv2 : iv < 2) :
    iprop(Reads (WritableGeAt (prog := prog) b hi) ∧
      (bitfieldPt prog.tags b off lo hi tag fld bs 1 fty old? ∗
        ▷ (bitfieldPt prog.tags b off lo hi tag fld bs 1 fty (some (.int ik iv)) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.storeBitfield base tag fld val) k tysL env blks Q := by
  unfold bitfieldPt
  refine wpA_frag _ _ _ ?_
  intro o σ h F ⟨blk, hblk, hszGe, hrw, hro⟩ ⟨fl, raw, hfl, hlen, _, hraw⟩ hop loc addr' tys sblks hl K' rest
  obtain ⟨svB, hevB, htoB⟩ := pureEval_sound (prog := prog) (addrLocals := addr')
    (globals := σ.g) (m := σ.m) hl.vals hbase
  obtain ⟨so, sub, rfl, hso, hloSub, hhiSub⟩ := toAbsVal_ptr htoB
  subst hso hloSub hhiSub
  obtain ⟨svV, hevV, htoV⟩ := pureEval_sound (prog := prog) (addrLocals := addr')
    (globals := σ.g) (m := σ.m) hl.vals hval
  obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoV hcast
  cases sv' with
  | int k' bv =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.int.injEq] at htoSv'
    obtain ⟨rfl, hivEq⟩ := htoSv'
    have hnb : (bs + 1 + 7) / 8 = 1 := by omega
    rw [hnb] at hlen
    rcases raw with _ | ⟨mb, _ | _⟩
    · simp at hlen
    · have hflTy : fl.ty = fty := hfl.2.2.2.2.1
      have hcastFl : Eval.evalCast fl.ty svV = some (.int k' bv) := by rwa [hflTy]
      obtain ⟨mb', hupd, hdec⟩ := decodeBitfieldRaw_updateBitfieldRaw_u1 hfl.2.1 hbs
        (by rwa [hflTy]) hu (by rwa [hflTy]) (mb := mb) (bv := bv)
      obtain ⟨m', h', hwr, hraw', hc', hh', hsd', hro'⟩ :=
        writeBitfield_of_rawBytes hblk hrw hro hop.1 hop.2.1 hraw hfl.2.1 hfl.2.2.1 hfl.2.2.2.1
          hfl.2.2.2.2.2.1 hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2 hszGe (by simp [hnb]) hupd
      have hbvToNat : (bv.toNat : Int) = iv := by
        simpa [hu] using hivEq
      have hmodEq : ((bv.toNat % 2 : Nat) : Int) = iv := by omega
      have htoNew : toAbsVal (.int k' (BitVec.ofInt k'.bits ((bv.toNat % 2 : Nat) : Int))) =
          some (.int k' iv) := by
        rw [hmodEq]
        simp only [toAbsVal, hu, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, AbsVal.int.injEq,
          true_and]
        have hbitsPos : 0 < k'.bits := by cases k' <;> decide
        have h2pow : 2 ≤ 2 ^ k'.bits := by
          have : 2 ^ 1 ≤ 2 ^ k'.bits := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
          simpa using this
        have hof : (BitVec.ofInt k'.bits iv).toNat = iv.toNat := by
          rw [BitVec.toNat_ofInt]
          have : iv % ((2 ^ k'.bits : Nat) : Int) = iv := Int.emod_eq_of_lt hiv0 (by omega)
          rw [this]
        rw [hof]; omega
      exact ⟨m', h', stepStmt_storeBitfield_ok hevB hfl.1 hevV hcastFl hwr,
        ⟨fl, [mb'], hfl, by simp [hnb], ⟨_, hdec, htoNew⟩, hraw'⟩,
        ⟨hc', hh', hop.2.2.1, (fun bs hbs => let ⟨b', hr⟩ := hop.2.2.2.1 bs hbs; ⟨b', hro' b' bs hr⟩),
          hop.2.2.2.2⟩, Nat.le_of_eq hsd'.symm⟩
    · simp at hlen
  | void | bool _ | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef | agg _ =>
    simp [toAbsVal] at htoSv'

/-- Write a 1-bit unsigned bitfield backed by `WritableAt b sz`. -/
theorem wpA_storeBitfield_u1 {base val : Expr} {tag fld : String} {bs : Nat} {fty : CTy}
    {ik : IntKind} {b : Nat} {off : Int} {lo hi sz : Nat} {old? : Option AbsVal} {v : AbsVal} {iv : Int}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast fty v = some (.int ik iv))
    (hbs : bs < 8) (hty : fty.unqual = .int ik) (hu : ik.signed = false)
    (hnc : !fty.isConst = true) (hiv0 : 0 ≤ iv) (hiv2 : iv < 2) (hhiSz : hi ≤ sz) :
    iprop(Reads (WritableAt (prog := prog) b sz) ∧
      (bitfieldPt prog.tags b off lo hi tag fld bs 1 fty old? ∗
        ▷ (bitfieldPt prog.tags b off lo hi tag fld bs 1 fty (some (.int ik iv)) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.storeBitfield base tag fld val) k tysL env blks Q :=
  (and_mono_left (reads_writableGe_of_writable (GF := GF) hhiSz)).trans
    (wpA_storeBitfield_u1_ge hbase hval hcast hbs hty hu hnc hiv0 hiv2)

/-- Non-consuming read of any bitfield `(bs, bw)` from a concrete `c99ByteSlice b byteOff (us.map some)`. -/
theorem wpA_loadBitfield_initBytes {dst : String} {base : Expr} {tag fld : String}
    {bs bw : Nat} {fty : CTy} {fl : FieldLayout} {b : Nat} {off : Int} {lo hi : Nat}
    {us : List UInt8}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hfl : BitfieldOk prog.tags off lo hi tag fld bs bw fty fl)
    (hlen : us.length = (bs + bw + 7) / 8)
    (hty : fty.unqual = .bool ∨ ∃ k, fty.unqual = .int k)
    (hdst : ∀ v, (∃ sv, decodeBitfieldRaw fl (us.map MemByte.byte) = some sv ∧ toAbsVal sv = some v) →
      ∃ v', castLocal tysL dst v = some v') :
    iprop((Reads (LiveAt (prog := prog) b hi) ∧
        lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us.map some))) ∧
      ▷ (∀ v', wpA prog ext K c .skip k tysL (env.update dst v') blks Q))
    ⊢ wpA prog ext K c (.loadBitfield dst base tag fld) k tysL env blks Q := by
  obtain ⟨sv, av, hdec, hto⟩ := decodeBitfieldRaw_concrete hfl.2.1 hfl.2.2.1 hfl.2.2.2.1
    (by rw [hfl.2.2.2.2.1]; exact hty)
  obtain ⟨v', hc⟩ := hdst av ⟨sv, hdec, hto⟩
  iintro H
  iapply wpA_read (s := .loadBitfield dst base tag fld) (k := k)
    (fun σ => LiveAt (prog := prog) b hi σ ∧
      ∃ F, Heaplet.Holds σ.g σ.m (Heaplet.op (Heaplet.ofBytesOnly b (off.toNat + fl.offset) (us.map MemByte.byte)) F))
    (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update dst v') (by
      intro o σ ⟨⟨blk, hblk, hsz⟩, F, hholds⟩ loc addr' tys sblks hl K' rest
      obtain ⟨svB, hevB, htoB⟩ := pureEval_sound (prog := prog) (addrLocals := addr')
        (globals := σ.g) (m := σ.m) hl.vals hbase
      obtain ⟨so, sub, rfl, hso, hloSub, hhiSub⟩ := toAbsVal_ptr htoB
      subst hso hloSub hhiSub
      have hrd : σ.m.readBitfield b so sub fl = some sv :=
        readBitfield_of_rawBytes hblk hholds ⟨Int.natCast_nonneg _, by rw [Int.toNat_natCast]⟩
          hfl.2.1 hfl.2.2.1 hfl.2.2.2.1 hfl.2.2.2.2.2.1 hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2
          hsz (by simpa using hlen) hdec
      obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys hto hc
      exact ⟨.skip, k, loc.insert dst sv', env.update dst v',
        stepStmt_loadBitfield_ok hevB hfl.1 hrd hset,
        ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩, rfl, rfl, rfl⟩)
  isplit
  · iapply reads_and
    isplit
    · icases H with ⟨⟨Hl, -⟩, -⟩; iexact Hl
    · icases H with ⟨⟨-, Hsl⟩, -⟩
      iapply reads_lift (fun _ _ F ⟨_, raw, hm, hrfl⟩ hop => by
        have hrawEq : raw = us.map MemByte.byte := bytesMatch_map_some_eq hm
        subst hrawEq; subst hrfl; rw [Int.toNat_natCast] at hop; exact ⟨F, hop.2.1⟩) $$ Hsl
  · icases H with ⟨-, Hk⟩
    iintro !> %s' %k' %env' ⟨%rfl, %rfl, %rfl⟩
    iapply Hk

/-- Store to any bitfield `(bs, bw)` inside a concrete `c99ByteSlice b byteOff (us.map some)`,
preserving byte concreteness (`∃ us', us'.length = us.length ∧ c99ByteSlice … (us'.map some)`). -/
theorem wpA_storeBitfield_initBytes {base val : Expr} {tag fld : String}
    {bs bw : Nat} {fty : CTy} {fl : FieldLayout} {b : Nat} {off : Int} {lo hi sz : Nat}
    {us : List UInt8} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast fty v = some v')
    (hfl : BitfieldOk prog.tags off lo hi tag fld bs bw fty fl)
    (hlen : us.length = (bs + bw + 7) / 8)
    (hnc : !fty.isConst = true)
    (hprim : (∃ x, v' = .bool x) ∨ (∃ k iv, v' = .int k iv)) (hhiSz : hi ≤ sz) :
    iprop(Reads (WritableAt (prog := prog) b sz) ∧
      (lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us.map some)) ∗
        ▷ (∀ us' : List UInt8, ⌜us'.length = us.length⌝ -∗
          lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us'.map some)) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.storeBitfield base tag fld val) k tysL env blks Q := by
  iintro H
  iapply wpA_frag (s' := .skip) (k' := k) (WritableAt (prog := prog) b sz)
    (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us.map some))
    (fun h => ∃ us' : List UInt8, us'.length = us.length ∧
      c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us'.map some) h) (by
      intro o σ h F ⟨blk, hblk, hszEq, hrw, hro⟩ ⟨hoff, raw, hm, hrfl⟩ hop loc addr' tys sblks hl K' rest
      have hrawEq : raw = us.map MemByte.byte := bytesMatch_map_some_eq hm
      subst hrawEq; subst hrfl
      obtain ⟨svB, hevB, htoB⟩ := pureEval_sound (prog := prog) (addrLocals := addr')
        (globals := σ.g) (m := σ.m) hl.vals hbase
      obtain ⟨so, sub, rfl, hso, hloSub, hhiSub⟩ := toAbsVal_ptr htoB
      subst hso hloSub hhiSub
      obtain ⟨svV, hevV, htoV⟩ := pureEval_sound (prog := prog) (addrLocals := addr')
        (globals := σ.g) (m := σ.m) hl.vals hval
      obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoV hcast
      have hflTy : fl.ty = fty := hfl.2.2.2.2.1
      have hcastFl : Eval.evalCast fl.ty svV = some sv' := by rwa [hflTy]
      have hsv : (∃ x, sv' = .bool x) ∨ (∃ k bv, sv' = .int k bv) := by
        cases sv' with
        | bool x => exact .inl ⟨x, rfl⟩
        | int k bv => exact .inr ⟨k, bv, rfl⟩
        | void | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef | agg _ =>
          rcases hprim with ⟨_, hx⟩ | ⟨_, _, hx⟩ <;> (rw [hx] at htoSv'; simp [toAbsVal] at htoSv')
      obtain ⟨us', husLen, hupd⟩ := updateBitfieldRaw_concrete (by rwa [hflTy]) hfl.2.1
        hfl.2.2.1 hfl.2.2.2.1 hlen hsv
      obtain ⟨m', h', hwr, hraw', hc', hh', hsd', hro'⟩ :=
        writeBitfield_of_rawBytes hblk hrw hro hop.1 hop.2.1 ⟨hoff, rfl⟩ hfl.2.1 hfl.2.2.1 hfl.2.2.2.1
          hfl.2.2.2.2.2.1 hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2 (by omega) (by simpa using hlen) hupd
      have hsl' : c99ByteSlice b ((so.toInt.toNat + fl.offset : Nat) : Int) (us'.map some) h' := by
        rcases hraw' with ⟨hoff', rfl⟩
        exact ⟨hoff', us'.map MemByte.byte, ⟨by simp, fun i hi => by
          have hi' : i < us'.length := by simpa using hi
          simp [hi']⟩, rfl⟩
      exact ⟨m', h', stepStmt_storeBitfield_ok hevB hfl.1 hevV hcastFl hwr,
        ⟨us', husLen, hsl'⟩,
        ⟨hc', hh', hop.2.2.1, (fun bs hbs => let ⟨b', hr⟩ := hop.2.2.2.1 bs hbs; ⟨b', hro' b' bs hr⟩),
          hop.2.2.2.2⟩, Nat.le_of_eq hsd'.symm⟩)
  isplit
  · icases H with ⟨Hw, -⟩; iexact Hw
  · icases H with ⟨-, ⟨Hsl, Hk⟩⟩
    isplitl [Hsl]; · iexact Hsl
    iintro !> Hout
    unfold lift
    icases Hout with ⟨%h', ⟨%us', %hlen', %hsl'⟩, Hown⟩
    iapply Hk $$ %us' %hlen'
    iexists h'; isplitr; · (ipureintro; exact hsl')
    iexact Hown

/-! ## Aggregate (struct / union by value) loads and stores -/

/-- Non-consuming struct/union-by-value load (`dst = *addr`) from an aligned `c99ByteSlice`,
yielding `AbsVal.agg bs'` with `bytesRefine bs bs'` (every concrete byte preserved). -/
theorem wpA_load_agg_byteSlice {dst : String} {addr : Expr} {ty dstTy : CTy}
    {b al : Nat} {off : Int} {lo hi : Nat} {bs : List (Option UInt8)}
    (hagg : (∃ tag, ty.unqual = .structTy tag) ∨ (∃ tag, ty.unqual = .unionTy tag))
    (hdst : tysL.lookup dst = some dstTy) (hdstTy : dstTy.unqual = ty.unqual)
    (hoff : 0 ≤ off) (hlen : bs.length = sizeofTy prog.tags ty.unqual) (hpos : 0 < bs.length)
    (halDiv : alignofTy prog.tags ty.unqual ∣ al)
    (hoffAl : off.toNat % alignofTy prog.tags ty.unqual = 0)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + bs.length ≤ hi) :
    iprop(((evalA prog env addr (.ptr b off lo hi) ∧
        (Reads (LiveAt (prog := prog) b hi) ∧ Reads (AlignedAt (prog := prog) b al))) ∧
        lift (c99ByteSlice b off bs)) ∧
      ▷ (∀ bs' : List (Option UInt8), ⌜bytesRefine bs bs'⌝ -∗
        wpA prog ext K c .skip k tysL (env.update dst (.agg bs')) blks Q))
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  unfold evalA
  iintro H
  iapply wpA_read (s := .load dst addr ty) (k := k)
    (fun σ => ((∀ loc addr', EnvAgree env loc → AddrEnvAgree env addr' →
        ∃ sv, Eval.evalExpr prog loc addr' σ.g σ.m addr = some sv ∧ toAbsVal sv = some (.ptr b off lo hi)) ∧
      (LiveAt (prog := prog) b hi σ ∧ AlignedAt (prog := prog) b al σ)) ∧
      ∃ h F, c99ByteSlice b off bs h ∧ Heaplet.Holds σ.g σ.m (Heaplet.op h F))
    (fun s' k' env' => s' = .skip ∧ k' = k ∧
      ∃ bs', bytesRefine bs bs' ∧ env' = env.update dst (.agg bs')) (by
      intro o σ ⟨⟨hevAddr, ⟨blk, hblk, hsz⟩, halAt⟩, h, F, hsl, hholds⟩ loc addr' tys sblks hl K' rest
      obtain ⟨svA, hevA, htoA⟩ := hevAddr loc addr' hl.vals hl.addrs
      obtain ⟨so, sub, rfl, hso, hloSub, hhiSub⟩ := toAbsVal_ptr htoA
      subst hso hloSub hhiSub
      have hbaseAl : blk.baseAddr % alignofTy prog.tags ty.unqual = 0 := by
        obtain ⟨q, hq⟩ := halDiv
        have h1 : blk.baseAddr % (alignofTy prog.tags ty.unqual * q) = 0 := by
          rw [← hq]; exact halAt blk hblk
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ q) (Nat.dvd_of_mod_eq_zero h1))
      have hbaseMod : (blk.baseAddr + so.toInt.toNat) % alignofTy prog.tags ty.unqual = 0 := by
        rw [Nat.add_mod, hbaseAl, hoffAl, Nat.zero_add, Nat.zero_mod]
      have hoffLt : so.toInt.toNat < 2 ^ 63 := by
        have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
      have hsoEq : so = Int64.ofInt so.toInt.toNat := by
        rw [Int.toNat_of_nonneg hoff]; exact (Int64.ofInt_toInt so).symm
      have hal : Mem.isAligned blk so (alignofTy prog.tags ty.unqual) = true := by
        rw [hsoEq]; exact isAligned_of_nat hoffLt (alignofTy_pos prog.tags ty.unqual) hbaseMod
      obtain ⟨raw, bs', hrd, htoAgg, href⟩ := readTyped_agg_of_byteSlice hagg hblk hholds hsl
        hlen hpos hal hlo hhi hsz
      have hcast : castLocal tysL dst (.agg bs') = some (.agg bs') := by
        unfold castLocal
        simp only [hdst, Interface.PureEval.evalCast, hdstTy]
        rcases hagg with ⟨tag, ht⟩ | ⟨tag, ht⟩ <;> simp [ht, Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?]
      obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys htoAgg hcast
      exact ⟨.skip, k, loc.insert dst sv', env.update dst (.agg bs'),
        stepStmt_load_ok hevA hrd hset,
        ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩,
        rfl, rfl, ⟨bs', href, rfl⟩⟩)
  isplit
  · iapply reads_and
    isplit
    · iapply reads_and
      isplit
      · icases H with ⟨⟨⟨Ha, -⟩, -⟩, -⟩; iexact Ha
      · iapply reads_and
        isplit
        · icases H with ⟨⟨⟨-, Hl, -⟩, -⟩, -⟩; iexact Hl
        · icases H with ⟨⟨⟨-, -, Hal⟩, -⟩, -⟩; iexact Hal
    · icases H with ⟨⟨-, Hsl⟩, -⟩
      iapply reads_lift (fun _ h F hsl hop => ⟨h, F, hsl, hop.2.1⟩) $$ Hsl
  · icases H with ⟨-, Hk⟩
    iintro !> %s' %k' %env' ⟨%rfl, %rfl, %bs', %href, %rfl⟩
    iapply Hk $$ %bs' %href

/-- Struct/union-by-value store (`*addr = val`) into an aligned writable `c99ByteSlice`,
replacing `oldBs` with `newBs`. -/
theorem wpA_store_agg_byteSlice {addr val : Expr} {ty : CTy}
    {b al : Nat} {off : Int} {lo hi sz : Nat} {oldBs newBs : List (Option UInt8)}
    (hagg : (∃ tag, ty.unqual = .structTy tag) ∨ (∃ tag, ty.unqual = .unionTy tag))
    (hnc : !ty.isConst = true)
    (hval : Interface.PureEval.evalExpr env val = some (.agg newBs))
    (hoff : 0 ≤ off) (hlenOld : oldBs.length = sizeofTy prog.tags ty.unqual)
    (hlenNew : newBs.length = sizeofTy prog.tags ty.unqual)
    (halDiv : alignofTy prog.tags ty.unqual ∣ al)
    (hoffAl : off.toNat % alignofTy prog.tags ty.unqual = 0)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + newBs.length ≤ hi) (hhiSz : hi ≤ sz) :
    iprop((evalA prog env addr (.ptr b off lo hi) ∧
        (Reads (WritableAt (prog := prog) b sz) ∧ Reads (AlignedAt (prog := prog) b al))) ∧
      (lift (c99ByteSlice b off oldBs) ∗
        ▷ (lift (c99ByteSlice b off newBs) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr ty val) k tysL env blks Q := by
  refine .trans (and_mono_left ((and_mono_right reads_and).trans reads_and)) (wpA_frag _ _ _ ?_)
  intro o σ h F ⟨hevAddr, ⟨blk, hblk, hszEq, hrw, hro⟩, halAt⟩ hsl hop loc addr' tys sblks hl K' rest
  obtain ⟨svA, hevA, htoA⟩ := hevAddr loc addr' hl.vals hl.addrs
  obtain ⟨so, sub, rfl, hso, hloSub, hhiSub⟩ := toAbsVal_ptr htoA
  subst hso hloSub hhiSub
  obtain ⟨svV, hevV, htoV⟩ := pureEval_sound (prog := prog) (addrLocals := addr')
    (globals := σ.g) (m := σ.m) hl.vals hval
  have hcastAbs : Interface.PureEval.evalCast ty (.agg newBs) = some (.agg newBs) := by
    unfold Interface.PureEval.evalCast
    rcases hagg with ⟨tag, ht⟩ | ⟨tag, ht⟩ <;> simp [ht, Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?]
  obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoV hcastAbs
  have hbaseAl : blk.baseAddr % alignofTy prog.tags ty.unqual = 0 := by
    obtain ⟨q, hq⟩ := halDiv
    have h1 : blk.baseAddr % (alignofTy prog.tags ty.unqual * q) = 0 := by
      rw [← hq]; exact halAt blk hblk
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ q) (Nat.dvd_of_mod_eq_zero h1))
  have hbaseMod : (blk.baseAddr + so.toInt.toNat) % alignofTy prog.tags ty.unqual = 0 := by
    rw [Nat.add_mod, hbaseAl, hoffAl, Nat.zero_add, Nat.zero_mod]
  have hoffLt : so.toInt.toNat < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hsoEq : so = Int64.ofInt so.toInt.toNat := by
    rw [Int.toNat_of_nonneg hoff]; exact (Int64.ofInt_toInt so).symm
  have hal : Mem.isAligned blk so (alignofTy prog.tags ty.unqual) = true := by
    rw [hsoEq]; exact isAligned_of_nat hoffLt (alignofTy_pos prog.tags ty.unqual) hbaseMod
  obtain ⟨m', h', hwr, hsl', hc', hh', hsd', hro'⟩ :=
    writeTyped_agg_of_byteSlice hagg hnc hblk hrw hro hop.1 hop.2.1 hsl htoSv'
      hlenOld hlenNew hal hlo hhi (by omega)
  exact ⟨m', h', stepStmt_store_ok hevA hevV hcastSv hwr, hsl',
    ⟨hc', hh', hop.2.2.1, (fun bs hbs => let ⟨b', hr⟩ := hop.2.2.2.1 bs hbs; ⟨b', hro' b' bs hr⟩),
      hop.2.2.2.2⟩, Nat.le_of_eq hsd'.symm⟩

/-! ## Read-only `const` global tables passed by pointer (`c99RoGlobal`, `roTable`) -/

/-- Heaplet predicate witnessing that read-only global `sym` lives at block `b` with size `sz`. -/
def c99RoGlobal (sym : SymRef) (b sz : Nat) : Logic.Interface.IProp Heaplet :=
  fun h => ∃ bm : BlockMeta, bm.size = sz ∧ bm.perm = .ro ∧ h = ofRoGlobalMeta sym b bm

/-- Duplicable Iris assertion witnessing that block `b` (size `sz`) holds the permanent read-only
`const` global byte table `ubs` (usable both through `addrOfGlobal` and through any pointer
parameter pointing into `b`). -/
def roTable (prog : Program) (b sz : Nat) (ubs : List UInt8) : IProp GF :=
  iprop(∃ g : GlobalDef,
    ⌜g ∈ prog.globals ∧ g.isConst = true ∧ g.ty.isConst = false ∧
      evalPureConstBytes prog.tags g = some ubs ∧ sz = max 1 (sizeofTy prog.tags g.ty)⌝ ∗
    lift (c99RoGlobal g.sym b sz))

/-- Zero-step introduction of `lift (c99RoGlobal g.sym b sz) ∗ roTable prog b sz ubs` for any
read-only `const` global table `g ∈ prog.globals` with pure byte initializer `ubs`. -/
theorem wpA_intro_roGlobal {g : GlobalDef} {ubs : List UInt8} {sz : Nat} {s : Stmt}
    (hg : g ∈ prog.globals) (hgc : g.isConst = true) (hgtc : g.ty.isConst = false)
    (hubs : evalPureConstBytes prog.tags g = some ubs)
    (hsz : sz = max 1 (sizeofTy prog.tags g.ty)) :
    iprop(∀ b : BlockId,
      lift (c99RoGlobal g.sym b sz) -∗ roTable prog b sz ubs -∗
      wpA prog ext K c s k tysL env blks Q)
    ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA wpC
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_intro_roGlobal hg hgc hgtc hubs
  iintro %b %bm %hbm Hro
  have hdup : Heaplet.compat (ofRoGlobalMeta g.sym b bm) (ofRoGlobalMeta g.sym b bm) ∧
      Heaplet.op (ofRoGlobalMeta g.sym b bm) (ofRoGlobalMeta g.sym b bm) = ofRoGlobalMeta g.sym b bm := by
    refine ⟨⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
      fun _ => .inr (.inr rfl), fun _ => .inr (.inr rfl),
      fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
      ⟨fun _ => ⟨.inl rfl, .inl rfl, .inr rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩,
       fun _ => ⟨.inl rfl, .inl rfl⟩, fun _ => .inl rfl⟩⟩, ?_⟩
    apply Heaplet.ext
    · rfl
    all_goals
      intro x
      simp only [Heaplet.op, Heaplet.optOp, ofRoGlobalMeta, Heaplet.empty]
      try (by_cases h : x = b <;> simp [h])
      try (by_cases h : x = g.sym <;> simp [h])
  ihave Hro2 : ownFrag (Heaplet.op (ofRoGlobalMeta g.sym b bm) (ofRoGlobalMeta g.sym b bm)) $$ [Hro]
  · rw [hdup.2]; iexact Hro
  icases (ownFrag_op hdup.1).mp $$ Hro2 with ⟨H1, H2⟩
  iapply H $$ %b [H1] [H2] %loc %addr %tys %sblks %hl %rest %Φ Hk
  · unfold lift; iexists (ofRoGlobalMeta g.sym b bm); iframe; ipureintro; exact ⟨bm, hbm.1.trans hsz.symm, hbm.2, rfl⟩
  · unfold roTable lift; iexists g; isplitr; · (ipureintro; exact ⟨hg, hgc, hgtc, hubs, hsz⟩)
    iexists (ofRoGlobalMeta g.sym b bm); iframe; ipureintro; exact ⟨bm, hbm.1.trans hsz.symm, hbm.2, rfl⟩

/-- Evaluate `addrOfGlobal sym gty` to `.ptr b 0 0 sz` non-consumingly from `lift (c99RoGlobal sym b sz)`. -/
theorem evalA_roGlobal {sym : SymRef} {gty : CTy} {b sz : Nat} :
    lift (GF := GF) (c99RoGlobal sym b sz)
    ⊢ evalA prog env (.addrOfGlobal sym gty) (.ptr b 0 0 sz) :=
  reads_lift fun σ _ F ⟨bm, hsz, _, hrfl⟩ hop _ _ _ _ => by
    subst hrfl
    have hga : (Heaplet.op (ofRoGlobalMeta sym b bm) F).globAddrs sym = some b := by
      simp [Heaplet.op, Heaplet.optOp, ofRoGlobalMeta]
    have hbm : (Heaplet.op (ofRoGlobalMeta sym b bm) F).blkMeta b = some bm := by
      simp [Heaplet.op, Heaplet.optOp, ofRoGlobalMeta]
    obtain ⟨gty', hgl⟩ := hop.2.1.2.2.2.2.2.1 sym b hga
    obtain ⟨blk, hblk, hbSz, _, _, _, _⟩ := hop.2.1.2.2.2.2.1 b bm hbm
    refine ⟨.ptr b 0 (Mem.fullSubObj blk), ?_, ?_⟩
    · simp [Eval.evalExpr, hgl, hblk]
    · simp [toAbsVal, Mem.fullSubObj, hbSz, hsz]

/-- Non-consuming state predicate witnessing that block `b` (size `sz`) holds read-only bytes `ubs`. -/
def RoTableAt {prog : Program} (b sz : Nat) (ubs : List UInt8) (σ : CState prog) : Prop :=
  ∃ blk : Block, σ.m.blocks b = some blk ∧ blk.size = sz ∧ ubs.length ≤ blk.size ∧
    ∀ i (hi : i < ubs.length), blk.bytes i = .byte (ubs[i]'hi)

theorem reads_roTable {b sz : Nat} {ubs : List UInt8} :
    roTable (GF := GF) prog b sz ubs ⊢ Reads (prog := prog) (RoTableAt b sz ubs) := by
  unfold roTable
  iintro ⟨%g, ⟨%hg, %hgc, %hgtc, %hubs, %hsz⟩, Hrg⟩
  iapply reads_mono (φ := fun σ =>
      (∃ b' gty' blk', σ.g[g.sym]? = some (b', gty') ∧ σ.m.blocks b' = some blk' ∧
        blk'.size = max 1 (sizeofTy prog.tags g.ty) ∧ blk'.perm = .ro ∧
        blk'.baseAddr % max 1 (alignofTy prog.tags g.ty) = 0 ∧ ubs.length ≤ blk'.size ∧
        ∀ i (hi : i < ubs.length), blk'.bytes i = .byte (ubs[i]'hi)) ∧
      (∃ gty blk, σ.g[g.sym]? = some (b, gty) ∧ σ.m.blocks b = some blk ∧ blk.size = sz))
    (fun _ ⟨⟨b', gty', blk', hgl', hblk', _, _, _, hlen, hbytes⟩, ⟨gty, blk, hgl, hblk, hbSz⟩⟩ => by
      rw [hgl] at hgl'; cases hgl'
      rw [hblk'] at hblk; cases hblk
      exact ⟨blk', hblk', hbSz, hlen, hbytes⟩)
  iapply reads_and
  isplit
  · unfold Reads; iintro %σ Hσ; iapply stInterp_roGlobal hg hgc hgtc hubs σ $$ Hσ
  · iapply reads_lift (P := c99RoGlobal g.sym b sz) (fun σ _ F ⟨bm, hbmSz, _, hrfl⟩ hop => by
      subst hrfl
      have hga : (Heaplet.op (ofRoGlobalMeta g.sym b bm) F).globAddrs g.sym = some b := by
        simp [Heaplet.op, Heaplet.optOp, ofRoGlobalMeta]
      have hbm : (Heaplet.op (ofRoGlobalMeta g.sym b bm) F).blkMeta b = some bm := by
        simp [Heaplet.op, Heaplet.optOp, ofRoGlobalMeta]
      obtain ⟨gty', hgl⟩ := hop.2.1.2.2.2.2.2.1 g.sym b hga
      obtain ⟨blk, hblk, hbSz, _, _, _, _⟩ := hop.2.1.2.2.2.2.1 b bm hbm
      exact ⟨gty', blk, hgl, hblk, hbSz.trans hbmSz⟩) $$ Hrg

theorem reads_live_of_roTable {b sz hi : Nat} {ubs : List UInt8} (hhi : hi ≤ sz) :
    roTable (GF := GF) prog b sz ubs ⊢ Reads (prog := prog) (LiveAt b hi) :=
  reads_roTable.trans (reads_mono fun _ ⟨blk, hblk, hbSz, _, _⟩ => ⟨blk, hblk, by omega⟩)

/-- Non-consuming `i8` or `u8` load from any pointer into a read-only `roTable prog b sz ubs`. -/
theorem wpA_load_roTable_byte {dst : String} {addr : Expr} {ty : CTy} {ik : IntKind}
    {b sz lo hi i : Nat} {off : Int} {ubs : List UInt8} {v' : AbsVal}
    (hty : ty.unqual = .int ik) (hik : ik = .i8 ∨ ik = .u8)
    (hoff : 0 ≤ off) (hiEq : off.toNat = i) (hlt : i < ubs.length)
    (hlo : lo ≤ i) (hhi : i + 1 ≤ hi) (hhiSz : hi ≤ sz)
    (hc : castLocal tysL dst
      (.int ik (if ik = .i8 then Logic.Interface.u8ToI8 (ubs.getD i 0) else ((ubs.getD i 0).toNat : Int))) =
      some v') :
    iprop((evalA prog env addr (.ptr b off lo hi) ∧ roTable prog b sz ubs) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  have hgetD : ubs.getD i 0 = ubs[i]'hlt := by simp [List.getD, hlt]
  iintro H
  iapply wpA_read (s := .load dst addr ty) (k := k)
    (fun σ => (∀ loc addr', EnvAgree env loc → AddrEnvAgree env addr' →
        ∃ sv, Eval.evalExpr prog loc addr' σ.g σ.m addr = some sv ∧ toAbsVal sv = some (.ptr b off lo hi)) ∧
      RoTableAt (prog := prog) b sz ubs σ)
    (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update dst v') (by
      intro o σ ⟨hevA, blk, hblk, hbSz, _, hbytes⟩ loc addr' tys sblks hl K' rest
      obtain ⟨svA, hev, htoA⟩ := hevA loc addr' hl.vals hl.addrs
      obtain ⟨so, sub, rfl, hso, hloSub, hhiSub⟩ := toAbsVal_ptr htoA
      subst hso hloSub hhiSub
      obtain ⟨sv, hrd, htoSv⟩ := readTyped_byte_of_blk (so := so) (sub := sub)
        (byte := ubs.getD i 0) hty hik hblk (by rw [hiEq, hgetD]; exact hbytes i hlt)
        hoff (by omega) (by omega) (by omega)
      obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys htoSv hc
      exact ⟨.skip, k, loc.insert dst sv', env.update dst v',
        stepStmt_load_ok hev hrd hset,
        ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩, rfl, rfl, rfl⟩)
  isplit
  · iapply reads_and
    isplit
    · icases H with ⟨⟨Ha, -⟩, -⟩
      iapply (by unfold evalA; exact entails_refl : evalA (GF := GF) prog env addr (.ptr b off lo hi) ⊢ _) $$ Ha
    · icases H with ⟨⟨-, Ht⟩, -⟩; iapply reads_roTable $$ Ht
  · icases H with ⟨-, Hk⟩
    iintro !> %s' %k' %env' ⟨%rfl, %rfl, %rfl⟩
    iexact Hk

theorem wpA_load_roTable_i8 {dst : String} {addr : Expr} {ty : CTy}
    {b sz lo hi i : Nat} {off : Int} {ubs : List UInt8} {v' : AbsVal}
    (hty : ty.unqual = .int .i8)
    (hoff : 0 ≤ off) (hiEq : off.toNat = i) (hlt : i < ubs.length)
    (hlo : lo ≤ i) (hhi : i + 1 ≤ hi) (hhiSz : hi ≤ sz)
    (hc : castLocal tysL dst (.int .i8 (Logic.Interface.u8ToI8 (ubs.getD i 0))) = some v') :
    iprop((evalA prog env addr (.ptr b off lo hi) ∧ roTable prog b sz ubs) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q :=
  wpA_load_roTable_byte hty (.inl rfl) hoff hiEq hlt hlo hhi hhiSz hc

theorem wpA_load_roTable_u8 {dst : String} {addr : Expr} {ty : CTy}
    {b sz lo hi i : Nat} {off : Int} {ubs : List UInt8} {v' : AbsVal}
    (hty : ty.unqual = .int .u8)
    (hoff : 0 ≤ off) (hiEq : off.toNat = i) (hlt : i < ubs.length)
    (hlo : lo ≤ i) (hhi : i + 1 ≤ hi) (hhiSz : hi ≤ sz)
    (hc : castLocal tysL dst (.int .u8 ((ubs.getD i 0).toNat : Int)) = some v') :
    iprop((evalA prog env addr (.ptr b off lo hi) ∧ roTable prog b sz ubs) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q :=
  wpA_load_roTable_byte hty (.inr rfl) hoff hiEq hlt hlo hhi hhiSz hc

/-! ## Read-only `const` global tables with `MemByte` initializers (e.g. `fnPtr` vtables) -/

/-- Persistent read-only global table at block `b` (size `sz`, alignment `al`) with pure
`MemByte` contents `mbs` (supporting `fnPtr` tables, structs, and arrays). -/
def roMemTable (prog : Program) (b sz al : Nat) (mbs : List MemByte) : IProp GF :=
  iprop(∃ g : GlobalDef,
    ⌜g ∈ prog.globals ∧ g.isConst = true ∧ g.ty.isConst = false ∧
      evalPureConstMemBytes prog.tags g = some mbs ∧
      max 1 (sizeofTy prog.tags g.ty) = sz ∧
      max 1 (alignofTy prog.tags g.ty) = al⌝ ∗
    lift (c99RoGlobal g.sym b sz))

/-- Zero-step introduction of `lift (c99RoGlobal g.sym b sz) ∗ roMemTable prog b sz al mbs` for any
read-only `const` global `g ∈ prog.globals` with pure `MemByte` initializer `mbs`. -/
theorem wpA_intro_roMemGlobal {g : GlobalDef} {sz al : Nat} {mbs : List MemByte}
    (hg : g ∈ prog.globals) (hgc : g.isConst = true) (hgtc : g.ty.isConst = false)
    (hmbs : evalPureConstMemBytes prog.tags g = some mbs)
    (hsz : max 1 (sizeofTy prog.tags g.ty) = sz)
    (hal : max 1 (alignofTy prog.tags g.ty) = al) :
    iprop(∀ b : Nat,
      lift (c99RoGlobal g.sym b sz) -∗ roMemTable prog b sz al mbs -∗
      wpA prog ext K c s k tysL env blks Q)
    ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA wpC
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_intro_roMemGlobal hg hgc hgtc hmbs
  iintro %b %bm %hbm Hro
  have hdup : Heaplet.compat (ofRoGlobalMeta g.sym b bm) (ofRoGlobalMeta g.sym b bm) ∧
      Heaplet.op (ofRoGlobalMeta g.sym b bm) (ofRoGlobalMeta g.sym b bm) = ofRoGlobalMeta g.sym b bm := by
    refine ⟨⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
      fun _ => .inr (.inr rfl), fun _ => .inr (.inr rfl),
      fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
      ⟨fun _ => ⟨.inl rfl, .inl rfl, .inr rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩,
       fun _ => ⟨.inl rfl, .inl rfl⟩, fun _ => .inl rfl⟩⟩, ?_⟩
    apply Heaplet.ext
    · rfl
    all_goals
      intro x
      simp only [Heaplet.op, Heaplet.optOp, ofRoGlobalMeta, Heaplet.empty]
      try (by_cases h : x = b <;> simp [h])
      try (by_cases h : x = g.sym <;> simp [h])
  ihave Hro2 : ownFrag (Heaplet.op (ofRoGlobalMeta g.sym b bm) (ofRoGlobalMeta g.sym b bm)) $$ [Hro]
  · rw [hdup.2]; iexact Hro
  icases (ownFrag_op hdup.1).mp $$ Hro2 with ⟨H1, H2⟩
  iapply H $$ %b [H1] [H2] %loc %addr %tys %sblks %hl %rest %Φ Hk
  · unfold lift; iexists (ofRoGlobalMeta g.sym b bm); iframe; ipureintro; exact ⟨bm, hbm.1.trans hsz, hbm.2, rfl⟩
  · unfold roMemTable lift; iexists g; isplitr; · (ipureintro; exact ⟨hg, hgc, hgtc, hmbs, hsz, hal⟩)
    iexists (ofRoGlobalMeta g.sym b bm); iframe; ipureintro; exact ⟨bm, hbm.1.trans hsz, hbm.2, rfl⟩

/-- Non-consuming state predicate witnessing that block `b` (size `sz`, alignment `al`) holds
read-only `MemByte` table `mbs`. -/
def RoMemTableAt {prog : Program} (b sz al : Nat) (mbs : List MemByte) (σ : CState prog) : Prop :=
  ∃ blk : Block, σ.m.blocks b = some blk ∧ blk.size = sz ∧ blk.baseAddr % al = 0 ∧
    mbs.length ≤ blk.size ∧
    ∀ i (hi : i < mbs.length), blk.bytes i = mbs[i]'hi

theorem reads_roMemTable {b sz al : Nat} {mbs : List MemByte} :
    roMemTable (GF := GF) prog b sz al mbs ⊢ Reads (prog := prog) (RoMemTableAt b sz al mbs) := by
  unfold roMemTable
  iintro ⟨%g, ⟨%hg, %hgc, %hgtc, %hmbs, %hsz, %hal⟩, Hrg⟩
  iapply reads_mono (φ := fun σ =>
      (∃ b' gty' blk', σ.g[g.sym]? = some (b', gty') ∧ σ.m.blocks b' = some blk' ∧
        blk'.size = max 1 (sizeofTy prog.tags g.ty) ∧ blk'.perm = .ro ∧
        blk'.baseAddr % max 1 (alignofTy prog.tags g.ty) = 0 ∧ mbs.length ≤ blk'.size ∧
        ∀ i (hi : i < mbs.length), blk'.bytes i = mbs[i]'hi) ∧
      (∃ gty blk, σ.g[g.sym]? = some (b, gty) ∧ σ.m.blocks b = some blk ∧ blk.size = sz))
    (fun _ ⟨⟨b', gty', blk', hgl', hblk', _, _, hbase, hlen, hbytes⟩, ⟨gty, blk, hgl, hblk, hbSz⟩⟩ => by
      rw [hgl] at hgl'; cases hgl'
      rw [hblk'] at hblk; cases hblk
      rw [hal] at hbase
      exact ⟨blk', hblk', hbSz, hbase, hlen, hbytes⟩)
  iapply reads_and
  isplit
  · unfold Reads; iintro %σ Hσ; iapply stInterp_roMemGlobal hg hgc hgtc hmbs σ $$ Hσ
  · iapply reads_lift (P := c99RoGlobal g.sym b sz) (fun σ _ F ⟨bm, hbmSz, _, hrfl⟩ hop => by
      subst hrfl
      have hga : (Heaplet.op (ofRoGlobalMeta g.sym b bm) F).globAddrs g.sym = some b := by
        simp [Heaplet.op, Heaplet.optOp, ofRoGlobalMeta]
      have hbm : (Heaplet.op (ofRoGlobalMeta g.sym b bm) F).blkMeta b = some bm := by
        simp [Heaplet.op, Heaplet.optOp, ofRoGlobalMeta]
      obtain ⟨gty', hgl⟩ := hop.2.1.2.2.2.2.2.1 g.sym b hga
      obtain ⟨blk, hblk, hbSz, _, _, _, _⟩ := hop.2.1.2.2.2.2.1 b bm hbm
      exact ⟨gty', blk, hgl, hblk, hbSz.trans hbmSz⟩) $$ Hrg

theorem reads_live_of_roMemTable {b sz al hi : Nat} {mbs : List MemByte} (hhi : hi ≤ sz) :
    roMemTable (GF := GF) prog b sz al mbs ⊢ Reads (prog := prog) (LiveAt b hi) :=
  reads_roMemTable.trans (reads_mono fun _ ⟨blk, hblk, hbSz, _, _, _⟩ => ⟨blk, hblk, by omega⟩)

private theorem readTyped_fnPtr_of_blk {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {so : Int64} {sub : SubObj} {ty r : CTy} {ps : List CTy} {va : Bool}
    {sym : SymRef} {sig : CTy}
    (hty : ty.unqual = .fnPtr r ps va)
    (hsig : sig.unqual = .fnPtr r ps va)
    (hblk : m.blocks b = some blk)
    (hdec : Mem.decodePtr ((List.range 8).map fun k => blk.bytes (so.toInt.toNat + k)) =
      some (.fnPtr sym sig))
    (h0 : 0 ≤ so.toInt) (hal : (blk.baseAddr + so.toInt.toNat) % 8 = 0)
    (hlo : sub.lo ≤ so.toInt.toNat)
    (hhi : so.toInt.toNat + 8 ≤ sub.hi) (hsz : sub.hi ≤ blk.size) :
    ∃ sv, m.readTyped tags b so sub ty = some sv ∧ toAbsVal sv = some (.fnPtr sym sig) := by
  refine ⟨.fnPtr sym sig, ?_, rfl⟩
  have hin : Mem.inSubBounds blk sub so 8 = true := by
    simp only [Mem.inSubBounds, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, hlo, hhi, hsz⟩
  have haligned : Mem.isAligned blk so 8 = true := by
    simp only [Mem.isAligned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨h0, by omega⟩, hal⟩
  have hrb : m.readBytes b so sub 8 =
      some ((List.range 8).map fun k => blk.bytes (so.toInt.toNat + k)) := by
    simp [Mem.readBytes, hblk, hin, guard, Pure.pure]
  have hsigEq : (sig.unqual == .fnPtr r ps va) = true := by simp [hsig]
  simp only [Mem.readTyped, hty, sizeofTy, alignofTy, hblk, haligned, hrb, hdec, hsigEq,
    bind, Option.bind, guard, Pure.pure, gt_iff_lt, Nat.zero_lt_succ, decide_true, Bool.and_self, ↓reduceIte]

/-- Non-consuming function-pointer load from any pointer into a read-only `roMemTable prog b sz al mbs`. -/
theorem wpA_load_roMemTable_fnPtr {dst : String} {addr : Expr} {ty r : CTy}
    {ps : List CTy} {va : Bool} {sym : SymRef} {sig : CTy}
    {b sz al lo hi i : Nat} {off : Int} {mbs : List MemByte} {v' : AbsVal}
    (hty : ty.unqual = .fnPtr r ps va)
    (hsig : sig.unqual = .fnPtr r ps va)
    (hoff : 0 ≤ off) (hiEq : off.toNat = i)
    (hal8 : al % 8 = 0) (hi8 : i % 8 = 0)
    (hlt : i + 8 ≤ mbs.length)
    (hlo : lo ≤ i) (hhi : i + 8 ≤ hi) (hhiSz : hi ≤ sz)
    (hdec : Mem.decodePtr ((List.range 8).map fun k => mbs.getD (i + k) .undef) =
      some (.fnPtr sym sig))
    (hc : castLocal tysL dst (.fnPtr sym sig) = some v') :
    iprop((evalA prog env addr (.ptr b off lo hi) ∧ roMemTable prog b sz al mbs) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  iintro H
  iapply wpA_read (s := .load dst addr ty) (k := k)
    (fun σ => (∀ loc addr', EnvAgree env loc → AddrEnvAgree env addr' →
        ∃ sv, Eval.evalExpr prog loc addr' σ.g σ.m addr = some sv ∧ toAbsVal sv = some (.ptr b off lo hi)) ∧
      RoMemTableAt (prog := prog) b sz al mbs σ)
    (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update dst v') (by
      intro o σ ⟨hevA, blk, hblk, hbSz, hbAl, _, hbytes⟩ loc addr' tys sblks hl K' rest
      obtain ⟨svA, hev, htoA⟩ := hevA loc addr' hl.vals hl.addrs
      obtain ⟨so, sub, rfl, hso, hloSub, hhiSub⟩ := toAbsVal_ptr htoA
      subst hso hloSub hhiSub
      have hbase8 : blk.baseAddr % 8 = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal8) (Nat.dvd_of_mod_eq_zero hbAl))
      have hmap : ((List.range 8).map fun k => blk.bytes (so.toInt.toNat + k)) =
          ((List.range 8).map fun k => mbs.getD (i + k) .undef) := by
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        rw [hiEq, hbytes (i + k) (by omega)]
        simp [List.getD, show i + k < mbs.length by omega]
      obtain ⟨sv, hrd, htoSv⟩ := readTyped_fnPtr_of_blk (so := so) (sub := sub)
        hty hsig hblk (by rw [hmap]; exact hdec) hoff (by omega) (by omega) (by omega) (by omega)
      obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys htoSv hc
      exact ⟨.skip, k, loc.insert dst sv', env.update dst v',
        stepStmt_load_ok hev hrd hset,
        ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩, rfl, rfl, rfl⟩)
  isplit
  · iapply reads_and
    isplit
    · icases H with ⟨⟨Ha, -⟩, -⟩
      iapply (by unfold evalA; exact entails_refl : evalA (GF := GF) prog env addr (.ptr b off lo hi) ⊢ _) $$ Ha
    · icases H with ⟨⟨-, Ht⟩, -⟩; iapply reads_roMemTable $$ Ht
  · icases H with ⟨-, Hk⟩
    iintro !> %s' %k' %env' ⟨%rfl, %rfl, %rfl⟩
    iexact Hk

/-! ## Generic Byte-Slice, Bridge, and 4-Field Struct Helpers -/

theorem replicate_add {α : Type _} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_add]

/-- Combine an owned destination block with any readable-source predicate `M` into a single
`wpA_memcpy_slice` metadata bridge. -/
theorem owned_sep_readable_bridge (bDst : Nat) (dom : AllocDomain) (dsz : Nat)
    (M : Heaplet → Prop) (bSrc ssz : Nat) (hM : ∀ h, M h → c99ReadableBlock bSrc ssz h) :
    ∀ h, (@Logic.Interface.IProp.sep Heaplet _ (c99BlockOwned bDst dom dsz) M) h →
      c99WritableBlock bDst dsz h ∧ c99ReadableBlock bSrc ssz h := by
  rintro _ ⟨h1, h2, hc, rfl, ho, hm⟩
  exact ⟨c99Writable_mono_left _ _ _ _ hc (c99BlockOwned_writable _ _ _ _ ho),
    c99Readable_mono_right _ _ _ _ hc (hM _ hm)⟩

/-- Little-endian unsigned 32-bit value of four bytes. -/
def u32Of4 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216

/-- Little-endian signed 32-bit (`i32`) value of four bytes. -/
def i32Of4 (b0 b1 b2 b3 : UInt8) : Int :=
  let u := u32Of4 b0 b1 b2 b3
  if u < 2 ^ 31 then (u : Int) else (u : Int) - 2 ^ 32

theorem i32Of4_bounds (b0 b1 b2 b3 : UInt8) :
    -2147483648 ≤ i32Of4 b0 b1 b2 b3 ∧ i32Of4 b0 b1 b2 b3 ≤ 2147483647 := by
  have : b0.toNat < 256 := b0.toBitVec.isLt; have : b1.toNat < 256 := b1.toBitVec.isLt
  have : b2.toNat < 256 := b2.toBitVec.isLt; have : b3.toNat < 256 := b3.toBitVec.isLt
  unfold i32Of4 u32Of4; dsimp only; split <;> omega

private theorem nat_or_shift_eq_add : ∀ (s a b : Nat), a < 2 ^ s → a ||| (b <<< s) = a + b * 2 ^ s
  | 0, a, b, ha => by have : a = 0 := by omega
                      subst this; simp
  | s + 1, a, b, ha => by
      have ih := nat_or_shift_eq_add s (a / 2) b (by rw [Nat.pow_succ] at ha; omega)
      have htb : ∀ i, Nat.testBit (a ||| (b <<< (s + 1))) i = Nat.testBit (a + b * 2 ^ (s + 1)) i := by
        intro i
        cases i with
        | zero =>
          simp only [Nat.testBit_zero]
          have hm : (a + b * 2 ^ (s + 1)) % 2 = a % 2 := by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
          simp [hm]
        | succ k =>
          have hdiv : (a + b * 2 ^ (s + 1)) / 2 = a / 2 + b * 2 ^ s := by
            rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_succ, Nat.testBit_succ, hdiv, ← ih,
            Nat.testBit_or, Nat.testBit_shiftLeft]
          have hsub : k + 1 - (s + 1) = k - s := by omega
          have hle : (s + 1 ≤ k + 1) ↔ (s ≤ k) := by omega
          by_cases hs : s ≤ k
          · simp [hs, hle.mpr hs, hsub]
          · simp [hs, mt hle.mp hs]
      exact Nat.eq_of_testBit_eq htb

/-- Decoding four little-endian bytes as `i32` succeeds and abstracts to `i32Of4`. -/
theorem decodeVal_i32_4 (b0 b1 b2 b3 : UInt8) :
    decodeVal (.int .i32) ([b0, b1, b2, b3].map MemByte.byte) =
      some (.int .i32 (BitVec.ofNat 32 (u32Of4 b0 b1 b2 b3))) ∧
    toAbsVal (.int .i32 (BitVec.ofNat 32 (u32Of4 b0 b1 b2 b3))) =
      some (.int .i32 (i32Of4 b0 b1 b2 b3)) := by
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt; have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 256 := b2.toBitVec.isLt; have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hlt : u32Of4 b0 b1 b2 b3 < 2 ^ 32 := by unfold u32Of4; omega
  have hgo : Mem.decodeInt.go 0 0 [MemByte.byte b0, MemByte.byte b1, MemByte.byte b2, MemByte.byte b3] =
      some (u32Of4 b0 b1 b2 b3) := by
    simp only [Mem.decodeInt.go, Nat.zero_or, Nat.shiftLeft_zero, Option.some.injEq]
    rw [nat_or_shift_eq_add 8 _ _ (by omega), nat_or_shift_eq_add 16 _ _ (by omega),
      nat_or_shift_eq_add 24 _ _ (by omega)]; rfl
  constructor
  · simp only [decodeVal, CTy.unqual, Mem.decodeInt, IntKind.bytes, IntKind.bits, List.map,
      List.length_cons, List.length_nil, guard, Pure.pure, bind, Option.bind, Option.map]
    rw [hgo]; rfl
  · simp only [toAbsVal, IntKind.signed, ↓reduceIte, Option.some.injEq, AbsVal.int.injEq, _root_.true_and]
    unfold i32Of4
    change (BitVec.ofNat 32 (u32Of4 b0 b1 b2 b3)).toInt = _
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hmul : (2 * u32Of4 b0 b1 b2 b3 < 2 ^ 32) ↔ (u32Of4 b0 b1 b2 b3 < 2 ^ 31) := by omega
    by_cases h : u32Of4 b0 b1 b2 b3 < 2 ^ 31
    · simp [h, hmul.mpr h]
    · simp [h, mt hmul.mp h]

/-- Split a 32-byte uninitialized prefix of a heap-owned struct into four 8-byte `fieldPt`s
(at offsets 0, 8, 16, 24). -/
theorem struct4_8_of_undef {tags : TypeEnv} {b sz : Nat} {tag f0 f1 f2 f3 : String}
    {ty0 ty1 ty2 ty3 : CTy}
    (hf0 : FieldOk tags 0 0 sz tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hf1 : FieldOk tags 0 0 sz tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hf2 : FieldOk tags 0 0 sz tag f2 ty2 { name := f2, offset := 16, ty := ty2 })
    (hf3 : FieldOk tags 0 0 sz tag f3 ty3 { name := f3, offset := 24, ty := ty3 })
    (hs0 : sizeofTy tags ty0.unqual = 8) (hs1 : sizeofTy tags ty1.unqual = 8)
    (hs2 : sizeofTy tags ty2.unqual = 8) (hs3 : sizeofTy tags ty3.unqual = 8)
    (ha0 : alignofTy tags ty0.unqual ∣ 8) (ha1 : alignofTy tags ty1.unqual ∣ 8)
    (ha2 : alignofTy tags ty2.unqual ∣ 8) (ha3 : alignofTy tags ty3.unqual ∣ 8) :
    iprop(lift (GF := GF) (c99BlockOwned b .libcHeap sz) ∗ lift (c99ByteSlice b 0 (List.replicate 32 none)))
    ⊢ iprop(lift (c99BlockOwned b .libcHeap sz) ∗ lift (c99BlkSizeGe b sz) ∗
      fieldPt tags b 0 0 sz tag f0 ty0 none ∗ fieldPt tags b 0 0 sz tag f1 ty1 none ∗
      fieldPt tags b 0 0 sz tag f2 ty2 none ∗ fieldPt tags b 0 0 sz tag f3 ty3 none) := by
  iintro ⟨Hown, Hbs⟩
  icases lift_blockOwned_heap_dup_aligned $$ Hown with ⟨Hown, Hal⟩
  icases lift_blockOwned_dup_blkSizeGe b .libcHeap sz sz (Nat.le_refl _) $$ Hown with ⟨Hown, Hge⟩
  have hrep : List.replicate 32 (none : Option UInt8) =
      List.replicate 8 none ++ List.replicate 8 none ++ List.replicate 8 none ++ List.replicate 8 none := by
    simp only [replicate_add]
  rw [hrep]
  icases (lift_byteSlice_split b 0 _ _).mp $$ Hbs with ⟨Hbs, Hb3⟩
  icases (lift_byteSlice_split b 0 _ _).mp $$ Hbs with ⟨Hbs, Hb2⟩
  icases (lift_byteSlice_split b 0 _ _).mp $$ Hbs with ⟨Hb0, Hb1⟩
  have hd0 : alignofTy tags ty0.unqual ∣ 16 := Nat.dvd_trans ha0 (by decide)
  have hd1 : alignofTy tags ty1.unqual ∣ 16 := Nat.dvd_trans ha1 (by decide)
  have hd2 : alignofTy tags ty2.unqual ∣ 16 := Nat.dvd_trans ha2 (by decide)
  have hd3 : alignofTy tags ty3.unqual ∣ 16 := Nat.dvd_trans ha3 (by decide)
  have hm0 : (Int.toNat 0 + 0) % alignofTy tags ty0.unqual = 0 := by simp
  have hm1 : (Int.toNat 0 + 8) % alignofTy tags ty1.unqual = 0 := Nat.mod_eq_zero_of_dvd ha1
  have hm2 : (Int.toNat 0 + 16) % alignofTy tags ty2.unqual = 0 := Nat.mod_eq_zero_of_dvd hd2
  have hm3 : (Int.toNat 0 + 24) % alignofTy tags ty3.unqual = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha3 (by decide))
  ihave Hb0' := lift_byteSlice_cast (off2 := (((0 : Int).toNat + 0 : Nat) : Int)) (by decide) $$ Hb0
  ihave Hb1' := lift_byteSlice_cast (off2 := (((0 : Int).toNat + 8 : Nat) : Int)) (by simp) $$ Hb1
  ihave Hb2' := lift_byteSlice_cast (off2 := (((0 : Int).toNat + 16 : Nat) : Int)) (by simp) $$ Hb2
  ihave Hb3' := lift_byteSlice_cast (off2 := (((0 : Int).toNat + 24 : Nat) : Int)) (by simp) $$ Hb3
  ihave Hb0' := lift_byteSlice_bs_cast (bs2 := List.replicate (sizeofTy tags ty0.unqual) none) (by rw [hs0]) $$ Hb0'
  ihave Hb1' := lift_byteSlice_bs_cast (bs2 := List.replicate (sizeofTy tags ty1.unqual) none) (by rw [hs1]) $$ Hb1'
  ihave Hb2' := lift_byteSlice_bs_cast (bs2 := List.replicate (sizeofTy tags ty2.unqual) none) (by rw [hs2]) $$ Hb2'
  ihave Hb3' := lift_byteSlice_bs_cast (bs2 := List.replicate (sizeofTy tags ty3.unqual) none) (by rw [hs3]) $$ Hb3'
  icases fieldPt_of_byteSlice_owned_aligned hf0 (by omega) (Nat.le_refl _) hd0 hm0 $$ [$Hown $Hal $Hb0'] with ⟨Hown, Hal, Hf0⟩
  icases fieldPt_of_byteSlice_owned_aligned hf1 (by omega) (Nat.le_refl _) hd1 hm1 $$ [$Hown $Hal $Hb1'] with ⟨Hown, Hal, Hf1⟩
  icases fieldPt_of_byteSlice_owned_aligned hf2 (by omega) (Nat.le_refl _) hd2 hm2 $$ [$Hown $Hal $Hb2'] with ⟨Hown, Hal, Hf2⟩
  icases fieldPt_of_byteSlice_owned_aligned hf3 (by omega) (Nat.le_refl _) hd3 hm3 $$ [$Hown $Hal $Hb3'] with ⟨Hown, -, Hf3⟩
  iframe

/-- Reassemble four 8-byte `fieldPt`s (at offsets 0, 8, 16, 24) back into a 32-byte uninitialized
`c99ByteSlice`. -/
theorem struct4_8_to_undef {tags : TypeEnv} {b sz : Nat} {tag f0 f1 f2 f3 : String}
    {ty0 ty1 ty2 ty3 : CTy} {v0? v1? v2? v3? : Option AbsVal}
    (hf0 : FieldOk tags 0 0 sz tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hf1 : FieldOk tags 0 0 sz tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hf2 : FieldOk tags 0 0 sz tag f2 ty2 { name := f2, offset := 16, ty := ty2 })
    (hf3 : FieldOk tags 0 0 sz tag f3 ty3 { name := f3, offset := 24, ty := ty3 })
    (hs0 : sizeofTy tags ty0.unqual = 8) (hs1 : sizeofTy tags ty1.unqual = 8)
    (hs2 : sizeofTy tags ty2.unqual = 8) (hs3 : sizeofTy tags ty3.unqual = 8) :
    iprop(fieldPt (GF := GF) tags b 0 0 sz tag f0 ty0 v0? ∗ fieldPt tags b 0 0 sz tag f1 ty1 v1? ∗
      fieldPt tags b 0 0 sz tag f2 ty2 v2? ∗ fieldPt tags b 0 0 sz tag f3 ty3 v3?)
    ⊢ lift (c99ByteSlice b 0 (List.replicate 32 none)) := by
  iintro ⟨Hf0, Hf1, Hf2, Hf3⟩
  ihave Hb0 := fieldPt_to_byteSlice hf0 $$ Hf0
  ihave Hb1 := fieldPt_to_byteSlice hf1 $$ Hf1
  ihave Hb2 := fieldPt_to_byteSlice hf2 $$ Hf2
  ihave Hb3 := fieldPt_to_byteSlice hf3 $$ Hf3
  ihave Hb0 := lift_byteSlice_cast (off2 := 0) (by simp) $$ Hb0
  ihave Hb0 := lift_byteSlice_bs_cast (bs2 := List.replicate 8 none) (by rw [hs0]) $$ Hb0
  ihave Hb1 := lift_byteSlice_cast (off2 := 8) (by simp) $$ Hb1
  ihave Hb1 := lift_byteSlice_bs_cast (bs2 := List.replicate 8 none) (by rw [hs1]) $$ Hb1
  ihave Hb2 := lift_byteSlice_cast (off2 := 16) (by simp) $$ Hb2
  ihave Hb2 := lift_byteSlice_bs_cast (bs2 := List.replicate 8 none) (by rw [hs2]) $$ Hb2
  ihave Hb3 := lift_byteSlice_cast (off2 := 24) (by simp) $$ Hb3
  ihave Hb3 := lift_byteSlice_bs_cast (bs2 := List.replicate 8 none) (by rw [hs3]) $$ Hb3
  ihave H01 : lift (c99ByteSlice b 0 (List.replicate 16 none)) $$ [Hb0 Hb1]
  · iapply lift_byteSlice_bs_cast (show List.replicate 8 none ++ List.replicate 8 none = List.replicate 16 none by rw [replicate_add])
    iapply (lift_byteSlice_split b 0 _ _).mpr; isplitl [Hb0]; · iexact Hb0
    iapply lift_byteSlice_cast (off1 := 8) (by simp); iexact Hb1
  ihave H02 : lift (c99ByteSlice b 0 (List.replicate 24 none)) $$ [H01 Hb2]
  · iapply lift_byteSlice_bs_cast (show List.replicate 16 none ++ List.replicate 8 none = List.replicate 24 none by rw [replicate_add])
    iapply (lift_byteSlice_split b 0 _ _).mpr; isplitl [H01]; · iexact H01
    iapply lift_byteSlice_cast (off1 := 16) (by simp); iexact Hb2
  iapply lift_byteSlice_bs_cast (show List.replicate 24 none ++ List.replicate 8 none = List.replicate 32 none by rw [replicate_add])
  iapply (lift_byteSlice_split b 0 _ _).mpr; isplitl [H02]; · iexact H02
  iapply lift_byteSlice_cast (off1 := 24) (by simp); iexact Hb3

/-! ## Generic Pointer-Array Ownership & Stack-Scalar Bridges -/

/-- Contiguous array of 8-byte pointer slots at `b + idx * 8`, where each element `x ∈ xs`
is stored as `toPtr x` alongside its owned per-slot Iris resource `R x`. -/
def ptrElemArray {α : Type} (tags : TypeEnv) (b : Nat) (ty : CTy) (toPtr : α → AbsVal)
    (R : α → IProp GF) : Nat → List α → IProp GF
  | _, [] => iprop(emp)
  | idx, x :: rest => iprop(lift (c99PointsTo tags b ((idx * 8 : Nat) : Int) ty (some (toPtr x))) ∗
      R x ∗ ptrElemArray tags b ty toPtr R (idx + 1) rest)

/-- Build a `ptrElemArray` of `n` null-initialized elements from a zeroed heap byte slice. -/
theorem ptrElemArray_of_zeroSlice {α : Type} {tags : TypeEnv} {ty : CTy}
    {toPtr : α → AbsVal} {R : α → IProp GF} {empty : α}
    (hptr : (∃ t, ty.unqual = .ptr t) ∨ (∃ r p v, ty.unqual = .fnPtr r p v))
    (hNull : toPtr empty = .null) (hEmpty : ⊢ R empty) (b sz : Nat) :
    ∀ (idx n : Nat), (idx + n) * 8 ≤ sz →
      iprop(lift (GF := GF) (c99BlockOwned b .libcHeap sz) ∗ lift (c99BlockAligned b 16) ∗
        lift (c99ByteSlice b ((idx * 8 : Nat) : Int) (List.replicate (n * 8) (some 0))))
      ⊢ iprop(lift (c99BlockOwned b .libcHeap sz) ∗ lift (c99BlockAligned b 16) ∗
        ptrElemArray tags b ty toPtr R idx (List.replicate n empty))
  | _, 0, _ => by iintro ⟨Ho, Ha, -⟩; dsimp only [List.replicate, ptrElemArray]; iframe
  | idx, n + 1, hle => by
      iintro ⟨Ho, Ha, Hbs⟩
      rw [show List.replicate ((n + 1) * 8) (some (0 : UInt8)) =
          List.replicate 8 (some 0) ++ List.replicate (n * 8) (some 0) by rw [replicate_add]; congr 1; omega]
      icases (lift_byteSlice_split b ((idx * 8 : Nat) : Int) _ _).mp $$ Hbs with ⟨H0, Hrest⟩
      icases lift_zeroSlice_to_pointsTo_null (tags := tags) (ty := ty) hptr (by omega)
          (by rw [Int.toNat_natCast]; omega) (by decide) (by rw [Int.toNat_natCast]; omega) $$ [$Ho $Ha $H0]
        with ⟨Ho, Ha, Hpt⟩
      ihave Hrest' := lift_byteSlice_cast (off2 := (((idx + 1) * 8 : Nat) : Int)) (by simp; omega) $$ Hrest
      icases ptrElemArray_of_zeroSlice hptr hNull hEmpty b sz (idx + 1) n (by omega) $$ [$Ho $Ha $Hrest']
        with ⟨Ho, Ha, Hsl⟩
      dsimp only [List.replicate, ptrElemArray]; rw [hNull]; iframe; iapply hEmpty

/-- Convert a freshly `calloc`'d `n * 8`-byte block into a null-initialized `ptrElemArray`. -/
theorem ptrElemArray_of_calloc {α : Type} {tags : TypeEnv} {ty : CTy}
    {toPtr : α → AbsVal} {R : α → IProp GF} {empty : α}
    (hptr : (∃ t, ty.unqual = .ptr t) ∨ (∃ r p v, ty.unqual = .fnPtr r p v))
    (hNull : toPtr empty = .null) (hEmpty : ⊢ R empty) (b n : Nat) :
    iprop(lift (GF := GF) (c99BlockOwned b .libcHeap (n * 8)) ∗ lift (c99ByteSlice b 0 (List.replicate (n * 8) (some 0))))
    ⊢ iprop(lift (c99BlockOwned b .libcHeap (n * 8)) ∗ lift (c99BlkSizeGe b (n * 8)) ∗
      ptrElemArray tags b ty toPtr R 0 (List.replicate n empty)) := by
  iintro ⟨Ho, Hbs⟩; icases lift_blockOwned_heap_dup_aligned $$ Ho with ⟨Ho, Ha⟩
  icases lift_blockOwned_dup_blkSizeGe b .libcHeap (n * 8) (n * 8) (Nat.le_refl _) $$ Ho with ⟨Ho, Hge⟩
  icases ptrElemArray_of_zeroSlice (tags := tags) (ty := ty) (toPtr := toPtr) (R := R) (empty := empty)
      hptr hNull hEmpty b (n * 8) 0 n (by omega) $$ [$Ho $Ha $Hbs] with ⟨Ho, -, Hsl⟩; iframe

/-- Collapse a non-empty `ptrElemArray` back into an uninitialized `c99ByteSlice` ready for `free`. -/
theorem ptrElemArray_to_byteSlice {α : Type} {tags : TypeEnv} {ty : CTy}
    {toPtr : α → AbsVal} {R : α → IProp GF} (hsz : sizeofTy tags ty.unqual = 8) (b : Nat) :
    ∀ (idx : Nat) (xs : List α), 1 ≤ xs.length →
      ptrElemArray (GF := GF) tags b ty toPtr R idx xs
      ⊢ lift (c99ByteSlice b ((idx * 8 : Nat) : Int) (List.replicate (xs.length * 8) none))
  | _, [], h => by simp at h
  | idx, [_], _ => by
      dsimp only [ptrElemArray, List.length_singleton]; iintro ⟨Hpt, -, -⟩
      ihave H0 := lift_pointsTo_to_byteSlice $$ Hpt
      ihave H0 := lift_byteSlice_bs_cast (bs2 := List.replicate 8 none) (by rw [hsz]) $$ H0
      iexact H0
  | idx, _ :: y :: rest, _ => by
      change iprop(lift (c99PointsTo tags b ((idx * 8 : Nat) : Int) ty (some (toPtr _))) ∗
        R _ ∗ ptrElemArray tags b ty toPtr R (idx + 1) (y :: rest)) ⊢ _
      iintro ⟨Hpt, -, Hrest⟩
      ihave H0 := lift_pointsTo_to_byteSlice $$ Hpt
      ihave H0 := lift_byteSlice_bs_cast (bs2 := List.replicate 8 none) (by rw [hsz]) $$ H0
      ihave H1 := ptrElemArray_to_byteSlice hsz b (idx + 1) (y :: rest) (by simp) $$ Hrest
      iapply lift_byteSlice_bs_cast (show List.replicate 8 none ++ List.replicate ((y :: rest).length * 8) none =
        List.replicate ((_ :: y :: rest).length * 8) none by rw [replicate_add]; congr 1; simp; omega)
      iapply (lift_byteSlice_split b ((idx * 8 : Nat) : Int) _ _).mpr; isplitl [H0]; · iexact H0
      iapply lift_byteSlice_cast (off1 := (((idx + 1) * 8 : Nat) : Int)) (by simp; omega); iexact H1

/-- Focus slot `idx` of a `ptrElemArray`, yielding the slot points-to, its element resource,
and a wand rebuilding `xs.set idx x'`. -/
theorem ptrElemArray_focus {α : Type} {tags : TypeEnv} {ty : CTy}
    {toPtr : α → AbsVal} {R : α → IProp GF} (b : Nat) :
    ∀ (base : Nat) (xs : List α) (idx : Nat) (hidx : idx < xs.length),
      ptrElemArray (GF := GF) tags b ty toPtr R base xs
      ⊢ iprop(lift (c99PointsTo tags b (((base + idx) * 8 : Nat) : Int) ty (some (toPtr (xs[idx]'hidx)))) ∗
          R (xs[idx]'hidx) ∗
          (∀ x', lift (c99PointsTo tags b (((base + idx) * 8 : Nat) : Int) ty (some (toPtr x'))) -∗
            R x' -∗ ptrElemArray tags b ty toPtr R base (xs.set idx x')))
  | _, [], _, hidx => nomatch hidx
  | base, x :: rest, 0, _ => by
      dsimp only [ptrElemArray, Nat.add_zero, List.getElem_cons_zero, List.set_cons_zero]
      iintro ⟨Hpt, Hx, Hrest⟩; iframe; iintro %x' Hpt' Hx'; iframe
  | base, x :: rest, idx + 1, hidx => by
      have hidx' : idx < rest.length := by simpa using hidx
      dsimp only [ptrElemArray, List.getElem_cons_succ, List.set_cons_succ]; iintro ⟨Hpt0, Hx0, Hrest⟩
      icases ptrElemArray_focus b (base + 1) rest idx hidx' $$ Hrest with ⟨Hpt, Hx, Hw⟩
      have heq : base + 1 + idx = base + (idx + 1) := by omega
      isplitl [Hpt]; · (rw [← heq]; iexact Hpt)
      isplitl [Hx]; · iexact Hx
      iintro %x' Hpt' Hx'
      ihave Hpt'' : lift (c99PointsTo tags b (((base + 1 + idx) * 8 : Nat) : Int) ty (some (toPtr x'))) $$ [Hpt']
      · rw [heq]; iexact Hpt'
      ihave Hrest' := Hw $$ %x' Hpt'' Hx'; iframe

/-- Base-0 specialization of `ptrElemArray_focus` normalized to offset `(idx : Int) * 8`. -/
theorem ptrElemArray_focus0 {α : Type} {tags : TypeEnv} {ty : CTy}
    {toPtr : α → AbsVal} {R : α → IProp GF} (b : Nat) (xs : List α) (idx : Nat) (hidx : idx < xs.length) :
    ptrElemArray (GF := GF) tags b ty toPtr R 0 xs
    ⊢ iprop(lift (c99PointsTo tags b ((idx : Int) * 8) ty (some (toPtr (xs[idx]'hidx)))) ∗
        R (xs[idx]'hidx) ∗
        (∀ x', lift (c99PointsTo tags b ((idx : Int) * 8) ty (some (toPtr x'))) -∗
          R x' -∗ ptrElemArray tags b ty toPtr R 0 (xs.set idx x'))) := by
  have h := ptrElemArray_focus (GF := GF) (tags := tags) (ty := ty) (toPtr := toPtr) (R := R) b 0 xs idx hidx
  rw [Nat.zero_add, show ((idx * 8 : Nat) : Int) = (idx : Int) * 8 by omega] at h; exact h

/-- Split or concatenate a `ptrElemArray` along `xs ++ ys`. -/
theorem ptrElemArray_append {α : Type} {tags : TypeEnv} {ty : CTy}
    {toPtr : α → AbsVal} {R : α → IProp GF} (b : Nat) :
    ∀ (base : Nat) (xs ys : List α),
      ptrElemArray (GF := GF) tags b ty toPtr R base (xs ++ ys) ⊣⊢
        iprop(ptrElemArray tags b ty toPtr R base xs ∗ ptrElemArray tags b ty toPtr R (base + xs.length) ys)
  | base, [], ys => by
      dsimp only [List.nil_append, List.length_nil, Nat.add_zero, ptrElemArray]
      exact ⟨by iintro H; isplitr; (ipureintro; trivial); iexact H, by iintro ⟨-, H⟩; iexact H⟩
  | base, x :: xs, ys => by
      dsimp only [List.cons_append, List.length_cons, ptrElemArray]
      have ih := ptrElemArray_append (tags := tags) (ty := ty) (toPtr := toPtr) (R := R) b (base + 1) xs ys
      rw [show base + 1 + xs.length = base + (xs.length + 1) by omega] at ih
      exact ⟨by iintro ⟨Hpt, Hx, Hr⟩; icases ih.mp $$ Hr with ⟨H1, H2⟩; iframe,
        by iintro ⟨⟨Hpt, Hx, H1⟩, H2⟩; isplitl [Hpt]; iexact Hpt; isplitl [Hx]; iexact Hx; iapply ih.mpr; iframe⟩

/-- Append one slot `(x, R x)` at the end of a base-0 `ptrElemArray` using `(i : Int) * 8` offset. -/
theorem ptrElemArray_snoc {α : Type} {tags : TypeEnv} {ty : CTy}
    {toPtr : α → AbsVal} {R : α → IProp GF} (b i : Nat) (xs : List α) (x : α) (hlen : xs.length = i) :
    iprop(ptrElemArray (GF := GF) tags b ty toPtr R 0 xs ∗
      lift (c99PointsTo tags b ((i : Int) * 8) ty (some (toPtr x))) ∗ R x)
    ⊢ ptrElemArray tags b ty toPtr R 0 (xs ++ [x]) := by
  iintro ⟨Hxs, Hpt, Hx⟩
  iapply (ptrElemArray_append b 0 xs [x]).mpr
  isplitl [Hxs]; · iexact Hxs
  rw [Nat.zero_add, hlen]; dsimp only [ptrElemArray]
  rw [show ((i * 8 : Nat) : Int) = (i : Int) * 8 by omega]; iframe

/-- Split a `malloc`'d flexible-array struct (4×8-byte header + `klen`-byte payload + `tail`-byte padding)
into `fieldPt`s and byte slices. -/
theorem struct4_8_flex_of_malloc {tags : TypeEnv} {b klen tail : Nat} {tag f0 f1 f2 f3 : String}
    {ty0 ty1 ty2 ty3 : CTy}
    (hf0 : FieldOk tags 0 0 (32 + tail + klen) tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hf1 : FieldOk tags 0 0 (32 + tail + klen) tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hf2 : FieldOk tags 0 0 (32 + tail + klen) tag f2 ty2 { name := f2, offset := 16, ty := ty2 })
    (hf3 : FieldOk tags 0 0 (32 + tail + klen) tag f3 ty3 { name := f3, offset := 24, ty := ty3 })
    (hs0 : sizeofTy tags ty0.unqual = 8) (hs1 : sizeofTy tags ty1.unqual = 8)
    (hs2 : sizeofTy tags ty2.unqual = 8) (hs3 : sizeofTy tags ty3.unqual = 8)
    (ha0 : alignofTy tags ty0.unqual ∣ 8) (ha1 : alignofTy tags ty1.unqual ∣ 8)
    (ha2 : alignofTy tags ty2.unqual ∣ 8) (ha3 : alignofTy tags ty3.unqual ∣ 8) :
    iprop(lift (GF := GF) (c99BlockOwned b .libcHeap (32 + tail + klen)) ∗
      lift (c99ByteSlice b 0 (List.replicate (32 + tail + klen) none)))
    ⊢ iprop(lift (c99BlockOwned b .libcHeap (32 + tail + klen)) ∗ lift (c99BlkSizeGe b (32 + tail + klen)) ∗
      fieldPt tags b 0 0 (32 + tail + klen) tag f0 ty0 none ∗
      fieldPt tags b 0 0 (32 + tail + klen) tag f1 ty1 none ∗
      fieldPt tags b 0 0 (32 + tail + klen) tag f2 ty2 none ∗
      fieldPt tags b 0 0 (32 + tail + klen) tag f3 ty3 none ∗
      lift (c99ByteSlice b 32 (List.replicate klen none)) ∗
      lift (c99ByteSlice b ((32 + klen : Nat) : Int) (List.replicate tail none))) := by
  iintro ⟨Hown, Hbs⟩
  rw [show List.replicate (32 + tail + klen) (none : Option UInt8) =
      List.replicate 32 none ++ List.replicate klen none ++ List.replicate tail none by
    simp only [replicate_add]; congr 1; omega]
  icases (lift_byteSlice_split b 0 _ _).mp $$ Hbs with ⟨Hbs, Htail⟩
  icases (lift_byteSlice_split b 0 _ _).mp $$ Hbs with ⟨H32, Hkey⟩
  ihave Hkey := lift_byteSlice_cast (off2 := 32) (by simp) $$ Hkey
  ihave Htail := lift_byteSlice_cast (off2 := ((32 + klen : Nat) : Int)) (by simp; omega) $$ Htail
  icases struct4_8_of_undef hf0 hf1 hf2 hf3 hs0 hs1 hs2 hs3 ha0 ha1 ha2 ha3 $$ [$Hown $H32]
    with ⟨Hown, Hge, Hf0, Hf1, Hf2, Hf3⟩; iframe

/-- Reassemble a 4×8-byte flexible-array struct + concrete payload + tail padding into an uninitialized
`c99ByteSlice` ready for `free`. -/
theorem struct4_8_flex_to_free {tags : TypeEnv} {b tail : Nat} {kbs : List UInt8}
    {tag f0 f1 f2 f3 : String} {ty0 ty1 ty2 ty3 : CTy} {v0? v1? v2? v3? : Option AbsVal}
    (hf0 : FieldOk tags 0 0 (32 + tail + kbs.length) tag f0 ty0 { name := f0, offset := 0, ty := ty0 })
    (hf1 : FieldOk tags 0 0 (32 + tail + kbs.length) tag f1 ty1 { name := f1, offset := 8, ty := ty1 })
    (hf2 : FieldOk tags 0 0 (32 + tail + kbs.length) tag f2 ty2 { name := f2, offset := 16, ty := ty2 })
    (hf3 : FieldOk tags 0 0 (32 + tail + kbs.length) tag f3 ty3 { name := f3, offset := 24, ty := ty3 })
    (hs0 : sizeofTy tags ty0.unqual = 8) (hs1 : sizeofTy tags ty1.unqual = 8)
    (hs2 : sizeofTy tags ty2.unqual = 8) (hs3 : sizeofTy tags ty3.unqual = 8) :
    iprop(fieldPt (GF := GF) tags b 0 0 (32 + tail + kbs.length) tag f0 ty0 v0? ∗
      fieldPt tags b 0 0 (32 + tail + kbs.length) tag f1 ty1 v1? ∗
      fieldPt tags b 0 0 (32 + tail + kbs.length) tag f2 ty2 v2? ∗
      fieldPt tags b 0 0 (32 + tail + kbs.length) tag f3 ty3 v3? ∗
      lift (c99ByteSlice b 32 (kbs.map some)) ∗
      lift (c99ByteSlice b ((32 + kbs.length : Nat) : Int) (List.replicate tail none)))
    ⊢ lift (c99ByteSlice b 0 (List.replicate (32 + tail + kbs.length) none)) := by
  iintro ⟨Hf0, Hf1, Hf2, Hf3, Hkey, Htail⟩
  ihave H32 := struct4_8_to_undef hf0 hf1 hf2 hf3 hs0 hs1 hs2 hs3 $$ [$Hf0 $Hf1 $Hf2 $Hf3]
  ihave HkeyW := lift_byteSlice_weaken b 32 (kbs.map some) $$ Hkey
  ihave HkeyW := lift_byteSlice_bs_cast (bs2 := List.replicate kbs.length none) (by simp) $$ HkeyW
  ihave H0k : lift (c99ByteSlice b 0 (List.replicate (32 + kbs.length) none)) $$ [H32 HkeyW]
  · iapply lift_byteSlice_bs_cast (show List.replicate 32 none ++ List.replicate kbs.length none =
      List.replicate (32 + kbs.length) none by rw [replicate_add])
    iapply (lift_byteSlice_split b 0 _ _).mpr; isplitl [H32]; · iexact H32
    iapply lift_byteSlice_cast (off1 := 32) (by simp); iexact HkeyW
  iapply lift_byteSlice_bs_cast (show List.replicate (32 + kbs.length) none ++ List.replicate tail none =
    List.replicate (32 + tail + kbs.length) none by rw [replicate_add]; congr 1; omega)
  iapply (lift_byteSlice_split b 0 _ _).mpr; isplitl [H0k]; · iexact H0k
  iapply lift_byteSlice_cast (off1 := ((32 + kbs.length : Nat) : Int)) (by simp); iexact Htail

/-- Decode a 4-byte stack buffer into a typed `i32` points-to. -/
theorem stack_i32_of_bytes {tags : TypeEnv} (b : Nat) (b0 b1 b2 b3 : UInt8) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack 4) ∗ lift (c99BlockAligned b 4) ∗
      lift (c99ByteSlice b 0 ([b0, b1, b2, b3].map some)))
    ⊢ iprop(lift (c99BlockOwned b .stack 4) ∗
      lift (c99PointsTo tags b 0 (.int .i32) (some (.int .i32 (i32Of4 b0 b1 b2 b3))))) := by
  have hdec := decodeVal_i32_4 b0 b1 b2 b3; iintro ⟨Hown, Hal, Hbs⟩
  icases lift_byteSlice_concrete_to_pointsTo_owned_aligned (tags := tags) (ty := .int .i32) (us := [b0, b1, b2, b3])
      (by omega) (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
      (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
      (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
      hdec.1 hdec.2 $$ [$Hown $Hal $Hbs] with ⟨Hown, -, Hpt⟩; iframe

/-- Reconvert a typed `i32` points-to at offset 0 back into a 4-byte uninitialized slice. -/
theorem stack_i32_to_bytes {tags : TypeEnv} (b : Nat) (v? : Option AbsVal) :
    lift (GF := GF) (c99PointsTo tags b 0 (.int .i32) v?) ⊢ lift (c99ByteSlice b 0 (List.replicate 4 none)) := by
  iintro Hpt; ihave Hbs := lift_pointsTo_to_byteSlice $$ Hpt
  ihave Hbs := lift_byteSlice_bs_cast (bs2 := List.replicate 4 none) (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) $$ Hbs
  iexact Hbs

/-- Derive `Reads (MemReadable …)` from a readable-block predicate `M` and a concrete byte slice. -/
theorem reads_memReadable_of_readable_slice {M : Heaplet → Prop} {b : BlockId} {sz lo hi n : Nat}
    {off : Int} {kbs : List UInt8}
    (hM : ∀ h, M h → c99ReadableBlock b sz h)
    (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + n ≤ hi)
    (hsz : hi ≤ sz) (hlen : n ≤ kbs.length) :
    iprop(lift (GF := GF) M ∧ lift (c99ByteSlice b off (kbs.map some)))
    ⊢ Reads (prog := prog) (fun σ => MemReadable σ.m b off lo hi n) := by
  iintro H
  iapply reads_memReadable_of_byteSlice (b := b) (baseOff := off) (off := off) (lo := lo) (hi := hi) (n := n)
    (bs := kbs.map some) hoff hlo hhi (Nat.le_refl _) (by simp; omega)
    (fun i hi' => ⟨kbs[i]'(by omega), by simp [show i < kbs.length by omega]⟩)
  isplit
  · icases H with ⟨HM, -⟩; iapply reads_live_of_readable (sz := sz) hsz; iapply lift_mono hM; iexact HM
  · icases H with ⟨-, Hbs⟩; iexact Hbs

/-- Replacing bucket `idx` in a list of buckets updates total element count by `bkt'.length - bs[idx].length`. -/
theorem flatten_length_set {α : Type} (bs : List (List α)) (idx : Nat) (bkt' : List α)
    (hidx : idx < bs.length) :
    (bs.set idx bkt').flatten.length + (bs[idx]'hidx).length = bs.flatten.length + bkt'.length := by
  induction bs generalizing idx with
  | nil => cases hidx
  | cons x xs ih =>
    cases idx with
    | zero => simp; omega
    | succ k => simp only [List.set_cons_succ, List.getElem_cons_succ, List.flatten_cons, List.length_append]
                have := ih k (by simp at hidx; omega); omega

/-- Head pointer of a singly-linked list (`NULL` when empty). -/
def chainHead {α : Type} (nodePtr : α → AbsVal) : List α → AbsVal
  | [] => .null
  | e :: _ => nodePtr e

/-- Generic singly-linked list segment with per-node resource `R e nxt`. -/
def linkedChain {α : Type} (nodePtr : α → AbsVal) (R : α → AbsVal → IProp GF) :
    List α → AbsVal → IProp GF
  | [], hd => iprop(⌜hd = .null⌝)
  | e :: rest, hd =>
      iprop(⌜hd = nodePtr e⌝ ∗ R e (chainHead nodePtr rest) ∗
        linkedChain nodePtr R rest (chainHead nodePtr rest))

/-- Generic one-hole zipper for read/in-place-update traversal of a `linkedChain`. -/
def chainZip {α : Type} (nodePtr : α → AbsVal) (R : α → AbsVal → IProp GF) (full rem : List α) : IProp GF :=
  iprop(∀ rem' : List α, ⌜rem'.length = rem.length ∧ chainHead nodePtr rem' = chainHead nodePtr rem⌝ -∗
    linkedChain nodePtr R rem' (chainHead nodePtr rem') -∗
    ∃ full' : List α, ⌜full'.length = full.length ∧ chainHead nodePtr full' = chainHead nodePtr full⌝ ∗
      linkedChain nodePtr R full' (chainHead nodePtr full'))

theorem chainZip_init {α : Type} {nodePtr : α → AbsVal} {R : α → AbsVal → IProp GF} (full : List α) :
    ⊢ chainZip (GF := GF) nodePtr R full full := by
  unfold chainZip; iintro %rem' %h Hch; iexists rem'; isplitr; · (ipureintro; exact h)
  iexact Hch

theorem chainZip_step {α : Type} {nodePtr : α → AbsVal} {R : α → AbsVal → IProp GF}
    (full : List α) (e : α) (rest : List α) :
    iprop(chainZip (GF := GF) nodePtr R full (e :: rest) ∗ R e (chainHead nodePtr rest))
    ⊢ chainZip nodePtr R full rest := by
  unfold chainZip; iintro ⟨Hz, He⟩ %rem' ⟨%hlen, %hhd⟩ Hrem'
  iapply Hz $$ %(e :: rem') %(⟨by simp [hlen], rfl⟩)
  dsimp only [linkedChain]; isplitr; · (ipureintro; rfl)
  rw [hhd]; iframe

theorem chainZip_close {α : Type} {nodePtr : α → AbsVal} {R : α → AbsVal → IProp GF}
    (full rem rem' : List α) (hlen : rem'.length = rem.length) (hhd : chainHead nodePtr rem' = chainHead nodePtr rem) :
    iprop(chainZip (GF := GF) nodePtr R full rem ∗ linkedChain nodePtr R rem' (chainHead nodePtr rem'))
    ⊢ iprop(∃ full' : List α, ⌜full'.length = full.length ∧ chainHead nodePtr full' = chainHead nodePtr full⌝ ∗
        linkedChain nodePtr R full' (chainHead nodePtr full')) := by
  unfold chainZip; iintro ⟨Hz, Hch⟩; iapply Hz $$ %rem' %⟨hlen, hhd⟩ Hch

/-- Generic pointer-to-pointer anchor zipper (`T **anchor`) for in-place deletion/splicing in a `linkedChain`. -/
def ptrAnchorZip {α : Type} (tags : TypeEnv) (ptrTy : CTy) (nodePtr : α → AbsVal)
    (R : α → AbsVal → IProp GF) (bBase : Nat) (offBase : Int) (ab : Nat) (aoff : Int) (ahi : Nat) (pre : List α) : IProp GF :=
  iprop(∀ rem : List α, lift (c99BlkSizeGe ab ahi) -∗
    lift (c99PointsTo tags ab aoff ptrTy (some (chainHead nodePtr rem))) -∗
    linkedChain nodePtr R rem (chainHead nodePtr rem) -∗
    lift (c99PointsTo tags bBase offBase ptrTy (some (chainHead nodePtr (pre ++ rem)))) ∗
      linkedChain nodePtr R (pre ++ rem) (chainHead nodePtr (pre ++ rem)))

theorem ptrAnchorZip_init {α : Type} {tags : TypeEnv} {ptrTy : CTy} {nodePtr : α → AbsVal}
    {R : α → AbsVal → IProp GF} (bBase : Nat) (offBase : Int) (hi : Nat) :
    ⊢ ptrAnchorZip (GF := GF) tags ptrTy nodePtr R bBase offBase bBase offBase hi [] := by
  unfold ptrAnchorZip; iintro %rem - Hpt Hch; dsimp only [List.nil_append]; iframe

theorem ptrAnchorZip_step {α : Type} {tags : TypeEnv} {ptrTy : CTy} {nodePtr : α → AbsVal}
    {R : α → AbsVal → IProp GF} (bBase : Nat) (offBase : Int) (ab : Nat) (aoff : Int) (ahi : Nat)
    (ab' : Nat) (aoff' : Int) (ahi' : Nat) (pre : List α) (e : α) (nxt : AbsVal)
    (hOpen : R e nxt ⊢ iprop(lift (c99BlkSizeGe ab' ahi') ∗ lift (c99PointsTo tags ab' aoff' ptrTy (some nxt)) ∗
      (∀ rem : List α, lift (c99PointsTo tags ab' aoff' ptrTy (some (chainHead nodePtr rem))) -∗ R e (chainHead nodePtr rem)))) :
    iprop(ptrAnchorZip (GF := GF) tags ptrTy nodePtr R bBase offBase ab aoff ahi pre ∗ lift (c99BlkSizeGe ab ahi) ∗
      lift (c99PointsTo tags ab aoff ptrTy (some (nodePtr e))) ∗ R e nxt)
    ⊢ iprop(lift (c99BlkSizeGe ab' ahi') ∗ lift (c99PointsTo tags ab' aoff' ptrTy (some nxt)) ∗
        ptrAnchorZip tags ptrTy nodePtr R bBase offBase ab' aoff' ahi' (pre ++ [e])) := by
  unfold ptrAnchorZip; iintro ⟨Hz, Hage, Hapt, He⟩
  icases hOpen $$ He with ⟨Hge', Hpt', Hw'⟩
  isplitl [Hge']; · iexact Hge'
  isplitl [Hpt']; · iexact Hpt'
  iintro %rem - Hnx' Hrem; ihave He' := Hw' $$ %rem Hnx'
  ihave Hapt' : lift (c99PointsTo tags ab aoff ptrTy (some (chainHead nodePtr (e :: rem)))) $$ [Hapt]
  · dsimp only [chainHead]; iexact Hapt
  rw [List.append_assoc, List.singleton_append]; iapply Hz $$ %(e :: rem) Hage Hapt'
  dsimp only [linkedChain]; isplitr; · (ipureintro; rfl)
  iframe

theorem ptrAnchorZip_close {α : Type} {tags : TypeEnv} {ptrTy : CTy} {nodePtr : α → AbsVal}
    {R : α → AbsVal → IProp GF} (bBase : Nat) (offBase : Int) (ab : Nat) (aoff : Int) (ahi : Nat) (pre rem : List α) :
    iprop(ptrAnchorZip (GF := GF) tags ptrTy nodePtr R bBase offBase ab aoff ahi pre ∗ lift (c99BlkSizeGe ab ahi) ∗
      lift (c99PointsTo tags ab aoff ptrTy (some (chainHead nodePtr rem))) ∗
      linkedChain nodePtr R rem (chainHead nodePtr rem))
    ⊢ iprop(lift (c99PointsTo tags bBase offBase ptrTy (some (chainHead nodePtr (pre ++ rem)))) ∗
        linkedChain nodePtr R (pre ++ rem) (chainHead nodePtr (pre ++ rem))) := by
  unfold ptrAnchorZip; iintro ⟨Hz, Hage, Hapt, Hrem⟩; iapply Hz $$ %rem Hage Hapt Hrem

end

end Logic
