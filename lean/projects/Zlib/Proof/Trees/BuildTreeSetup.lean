import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup
import Zlib.Proof.Trees.BitlenRepair
import Zlib.Proof.Trees.Bitlen
import Zlib.Proof.Math.HuffmanOpt2
import Zlib.Proof.Math.HuffmanOpt3
import Zlib.Proof.Math.HuffFib2

/-!
# `build_tree` Setup, Combinators, Pure Merge Invariant, & Post-Merge Tail (`Zlib.Proof.TreesBuildTreeSetup`)

Provides:
1. Register encoding (`buildTreeRegs`), chained-assignment VC combinators, and `vcD_call_pqdownheap`.
2. Pure Huffman merge partition invariant (`MergeState`), `PShape` exit theorem, and exact 64-bit
   modular cancellation of `0..2` dummy leaves (`dummy_cancel_opt_static`).
3. `BuildTreePre`, `BuildTreePost`, loop annotations (`btLoop0Ann`–`btLoop3Ann`), and the
   post-Loop-3 tail proof (`buildTree_after_loop3_vc` calling `gen_bitlen` + `gen_codes`).
-/

namespace Zlib.Proof.TreesBuildTreeSetup

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBitlenRepair Zlib.Proof.TreesBitlen
  Zlib.Proof.Math.HuffmanOpt2

set_option maxRecDepth 4096

/-! ## 1. Pure Helpers, Register State, & Compact VC Combinators for `build_tree` -/

theorem TreeKind.elems_ge_19 (tk : TreeKind) : 19 ≤ tk.elems := by
  cases tk <;> decide

theorem TreeKind.maxLen_ge_7 (tk : TreeKind) : 7 ≤ tk.maxLen := by
  cases tk <;> decide

theorem rs64_split (F : Nat → BitVec 64) (a b : Nat) :
    rs64 F (a + b) = rs64 F a + rs64 (fun i => F (a + i)) b := by
  induction b with
  | zero => simp [rs64]
  | succ b ih => rw [Nat.add_succ, rs64_succ, rs64_succ, ih, BitVec.add_assoc]

theorem rs64_set_true {D : Nat → Bool} {V : Nat → BitVec 64} {nd n : Nat}
    (hnd : nd < n) (hf : D nd = false) :
    rs64 (fun u => if (if u = nd then true else D u) then V u else 0#64) n =
    rs64 (fun u => if D u then V u else 0#64) n + V nd := by
  have hsp : n = nd + (1 + (n - nd - 1)) := by omega
  conv => lhs; rw [hsp, rs64_split, rs64_split, rs64_succ, rs64_zero]
  conv => rhs; arg 1; rw [hsp, rs64_split, rs64_split, rs64_succ, rs64_zero]
  have hL : rs64 (fun u => if (if u = nd then true else D u) then V u else 0#64) nd =
      rs64 (fun u => if D u then V u else 0#64) nd :=
    rs64_congr (fun u hu => by simp [show u ≠ nd by omega])
  have hR : rs64 (fun i => if (if nd + (1 + i) = nd then true else D (nd + (1 + i))) then V (nd + (1 + i)) else 0#64) (n - nd - 1) =
      rs64 (fun i => if D (nd + (1 + i)) then V (nd + (1 + i)) else 0#64) (n - nd - 1) :=
    rs64_congr (fun i _ => by simp)
  rw [hL, hR]
  simp only [Nat.add_zero, ↓reduceIte, hf, Bool.false_eq_true, BitVec.zero_add]
  bv_omega

def loopAt4 (l0 l1 l2 l3 : LoopAnn) : Nat → Option LoopAnn
  | 0 => some l0
  | n + 1 => match n with
    | 0 => some l1
    | n + 1 => match n with
      | 0 => some l2
      | n + 1 => match n with
        | 0 => some l3
        | _ + 1 => none

def buildTreeRegs (stBid : BlockId) (tk : TreeKind) (stVal r_n r_m r_mc r_node : Val) : RegEnv :=
  [("node", r_node, .int .i32),
   ("max_code", r_mc, .int .i32),
   ("m", r_m, .int .i32),
   ("n", r_n, .int .i32),
   ("elems", .int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems), .int .i32),
   ("stree", stVal, .ptr ctDataConstTy),
   ("tree", .ptr stBid (Int64.ofNat tk.treeOff), .ptr ctDataCTy),
   ("desc", .ptr stBid (Int64.ofNat tk.descOff), .ptr (.typedef "tree_desc" (.structTy "tree_desc_s"))),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]

theorem buildTreeRegs_inj {st1 st2 : BlockId} {tk1 tk2 : TreeKind}
    {sv1 sv2 n1 n2 m1 m2 mc1 mc2 nd1 nd2 : Val}
    (heq : buildTreeRegs st1 tk1 sv1 n1 m1 mc1 nd1 = buildTreeRegs st2 tk2 sv2 n2 m2 mc2 nd2) :
    st1 = st2 ∧ tk1 = tk2 ∧ sv1 = sv2 ∧ n1 = n2 ∧ m1 = m2 ∧ mc1 = mc2 ∧ nd1 = nd2 := by
  unfold buildTreeRegs at heq
  injection heq with h_nd t1; injection t1 with h_mc t2; injection t2 with h_m t3
  injection t3 with h_n t4; injection t4 with _ t5; injection t5 with h_sv t6
  injection t6 with _ t7; injection t7 with h_ds t8; injection t8 with h_s _
  have hnd : nd1 = nd2 := by injection h_nd with _ h1; injection h1 with h2 _
  have hmc : mc1 = mc2 := by injection h_mc with _ h1; injection h1 with h2 _
  have hm : m1 = m2 := by injection h_m with _ h1; injection h1 with h2 _
  have hn : n1 = n2 := by injection h_n with _ h1; injection h1 with h2 _
  have hsv : sv1 = sv2 := by injection h_sv with _ h1; injection h1 with h2 _
  have hst : st1 = st2 := by injection h_s with _ h1; injection h1 with h2 _; injection h2
  have htk : tk1 = tk2 := by
    injection h_ds with _ h1; injection h1 with h2 _; injection h2 with _ hoff
    have hti := congrArg Int64.toInt hoff
    have b1 := tk1.bounds; have b2 := tk2.bounds
    rw [TreesBuild.int64_ofNat_toInt tk1.descOff (by omega), TreesBuild.int64_ofNat_toInt tk2.descOff (by omega)] at hti
    exact TreeKind.descOff_inj (by omega)
  exact ⟨hst, htk, hsv, hn, hm, hmc, hnd⟩

theorem u8_valIntNum {n : Nat} (hn : n < 256) :
    valIntNum .u8 (BitVec.ofNat IntKind.u8.bits n) = (n : Int) := by
  simp [valIntNum, show IntKind.u8.signed = false from rfl, Nat.mod_eq_of_lt hn]

theorem castVal_uch_of_i32 {m : Mem} {n : Nat} (hn : n < 2 ^ 31) :
    Sem.castVal m (.typedef "uch" (.int .u8))
      (.int .u8 (BitVec.ofInt IntKind.u8.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits n)))) =
      some (.int .u8 (BitVec.ofNat IntKind.u8.bits (n % 256))) := by
  rw [bv32_valIntNum (by omega) (by omega)]
  unfold Sem.castVal Sem.ofIntCast
  dsimp only [CTy.isVoid, CTy.unqual, CTy.intKind?]
  simp only [show IntKind.u8.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  congr 2

theorem vcBin_i32_div2 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a : Nat} {t1 t2 : CTy} {K : Val → CTy → Prop}
    (ht1 : t1.intKind? = some .i32) (ht2 : t2.intKind? = some .i32)
    (ha_lt : a < 2 ^ 31)
    (hk : K (.int .i32 (BitVec.ofInt IntKind.i32.bits ((a / 2 : Nat) : Int))) (.int .i32)) :
    vcBinary cfg tags m .div (.int .i32 (BitVec.ofInt IntKind.i32.bits a)) t1
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 2)) t2 K := by
  have htdiv : Int.tdiv (a : Int) 2 = ((a / 2 : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  unfold vcBinary; rw [ht1, ht2]; unfold vcIntBinOp
  dsimp only
  rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
  dsimp only [valIntNum, IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed]
  simp only [↓reduceIte, bv32_ti_ofNat ha_lt, show (BitVec.ofInt IntKind.i32.bits 2).toInt = 2 from rfl, htdiv]
  rw [show (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 by decide,
      show (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 by decide,
      decide_eq_true (by omega : (-2147483648 : Int) ≤ ↑(a / 2)),
      decide_eq_true (by omega : (↑(a / 2) : Int) ≤ 2147483647)]
  exact ⟨⟨by decide, fun _ => rfl⟩, hk⟩

/-- Evaluate `s->fld = rhsExpr` (discard) on an `i32` field of `internal_state`. -/
theorem vcD_stField_write_i32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar fld : String} {rhs : CExpr}
    {stBid : BlockId} {sblk : Block} {fd : FieldDesc} {v : Int}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk) (hrw : sblk.perm = .rw)
    (hsz_st : 5968 ≤ sblk.size) (hba : sblk.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd)
    (hnc : fd.ty.isConst = false) (hk_ty : fd.ty.unqual = .int .i32)
    (hoff_al : fd.off % 4 = 0) (hoff_sz : fd.off + 4 ≤ 5968)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv _ s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧
      vcCast s.mem fd.ty rv fun c _ => c = .int .i32 (BitVec.ofInt IntKind.i32.bits v))
    (hk : ∀ m',
      BlkMut s.mem m' stBid (fun i => fd.off ≤ i ∧ i < fd.off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat fd.off) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits v)) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat fd.off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var sVar) fld) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hnotAgg : isAggTy fd.ty = false := by unfold isAggTy; dsimp only; rw [hk_ty]
  rw [hnotAgg]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv _ s3 mv3 mh3 ⟨rfl, rfl, rfl, hcast⟩
  unfold vcAssignPlaceFinish
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  have hsz_eq : sizeofTy prog.tags fd.ty = 4 := by rw [← sizeofTy_unqual, hk_ty]; exact sizeofTy_int _ .i32
  rw [hoff_eq, hsz_eq]
  refine ⟨⟨sblk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  have hba4 : sblk.baseAddr.toNat % 4 = 0 := by omega
  obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := fd.ty) (k := .i32)
    (BitVec.ofInt IntKind.i32.bits v) hnc hk_ty hb hrw hba4 hoff_al
    (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  refine vcCast_mono_k (fun c _ hc => ?_) hcast
  subst hc
  exact ⟨by unfold ValScalarTyped; rw [hk_ty]; exact ⟨_, rfl⟩, by rw [hwr]; exact hk m' hbm hrd'⟩

/-- Evaluate `s->heap[++(s->heap_len)] = max_code = n;` in Loop 0 of `build_tree`. -/
theorem vcD_heap_preInc_assignVar
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {k n : Nat} {oldMc : Val}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs_lu : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hmc_lu : s.regs.lookup "max_code" = some (oldMc, .int .i32))
    (hn_lu : s.regs.lookup "n" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk_lt : k + 1 < 573) (hn_lt : n < 573)
    (hhl_rd : Sem.readVal prog.tags s.mem stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits k)))
    (hk : ∀ m1 m2,
      BlkMut s.mem m1 stBid (fun i => 5300 ≤ i ∧ i < 5304) →
      Sem.readVal prog.tags m1 stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits ((k + 1 : Nat) : Int))) →
      BlkMut m1 m2 stBid (fun i => 3008 + 4 * (k + 1) ≤ i ∧ i < 3008 + 4 * (k + 1) + 4) →
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (3008 + 4 * (k + 1))) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) →
      K { s with regs := s.regs.set "max_code" (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) (.int .i32),
                 mem := m2 }
        ["max_code"]
        [(stBid, Int64.ofNat (3008 + 4 * (k + 1)), 4), (stBid, 5300, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.index (.arrow (.var "s") "heap") (.incDec .preInc (.paren (.arrow (.var "s") "heap_len"))))
        (.assign .eq (.var "max_code") (.var "n"))) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  rw [vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_arrow_array htags hs_lu hsb fd_heap rfl (by decide) ?_
  dsimp only [CTy.unqual]
  refine vcR_stField_incDec_i32 (op := .preInc) (a := k) (a' := ((k + 1 : Nat) : Int))
    htags hs_lu hsb hsrw hssz hsba fd_heap_len rfl rfl (by decide) (by decide)
    (by dsimp only; omega) (by omega) (by omega) hhl_rd ?_
  intro m1 hbm1 hhl1
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm1.blkRel sblk hsb
  have hvi : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits ((k + 1 : Nat) : Int))) =
      some (.i32, ((k + 1 : Nat) : Int)) := by
    unfold Sem.valAsInt?; simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, bv32_ti_ofNat (n := k + 1) (by omega)]
  rw [hvi]
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m1 (.ptr stBid (Int64.ofNat 3008)) (.int .i32) ((k + 1 : Nat) : Int) =
      some (.ptr stBid (Int64.ofNat (3008 + 4 * (k + 1)))) := by
    unfold Sem.evalPtrAdd
    have hzf : ((((k + 1 : Nat) : Int) == 0) && cfg.allowAddZeroAny) = false := by
      have hne0 : (((k + 1 : Nat) : Int) == 0) = false := decide_eq_false (by omega)
      rw [hne0]; rfl
    simp only [hzf, Bool.false_eq_true, ↓reduceIte, hsb1, hsz4, bind, Option.bind, guard, pure, Pure.pure]
    rw [show (Int64.ofNat 3008).toInt = 3008 from rfl, hmeta1.sizeEq, show max (1 : Int) ((4 : Nat) : Int) = 4 by decide]
    have h1 : (0 : Int) ≤ 3008 + ((k + 1 : Nat) : Int) * 4 := by omega
    have h2 : 3008 + ((k + 1 : Nat) : Int) * 4 ≤ (sblk.size : Int) := by omega
    simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte]
    congr 2
    rw [show (3008 : Int) + ((k + 1 : Nat) : Int) * 4 = ((3008 + 4 * (k + 1) : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b _
  dsimp only; rw [hptrAdd]
  dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_assign_var_mk, hmc_lu, vcAssignVarCont_some, vcExprR_var_mk, hn_lu, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, List.not_mem_nil, rfl, ?_⟩
  dsimp only; rw [hmc_lu, vcAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [bv32_cast_bv (by omega) (by omega)]
  unfold vcAssignPlaceFinish; rw [hsz4]
  refine ⟨⟨sblk1, hsb1⟩, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    dsimp only [fd_heap_len]
    rw [TreesBuild.int64_ofNat_toInt (3008 + 4 * (k + 1)) (by omega), TreesBuild.int64_ofNat_toInt 5300 (by decide)]
    exact Or.inr (Or.inr (by omega))
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
  rw [bv32_cast_bv (by omega) (by omega)]
  have hba4 : sblk1.baseAddr.toNat % 4 = 0 := by rw [hmeta1.baseAddrEq]; omega
  obtain ⟨m2, hwr2, hbm2, hrd2⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .int .i32) (k := .i32)
    (off := 3008 + 4 * (k + 1)) (BitVec.ofInt IntKind.i32.bits n) rfl rfl hsb1 (hmeta1.permEq.symm.trans hsrw) hba4
    (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
    (by rw [hmeta1.sizeEq]; dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  rw [hwr2]
  exact hk m1 m2 hbm1 hhl1 hbm2 hrd2

/-- Evaluate `node = s->heap[++(s->heap_len)] = (max_code < 2 ? ++max_code : 0);` in Loop 1. -/
theorem vcD_var_heap_preInc_cond
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {k : Nat} {mc : Int} {oldNd : Val}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs_lu : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hnd_lu : s.regs.lookup "node" = some (oldNd, .int .i32))
    (hmc_lu : s.regs.lookup "max_code" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits mc), .int .i32))
    (hset_mc_nd : ∀ v, (s.regs.set "max_code" v (.int .i32)).lookup "node" = some (oldNd, .int .i32))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk_lt : k < 2) (hmc_lo : -1 ≤ mc) (hmc_hi : mc < 286)
    (hhl_rd : Sem.readVal prog.tags s.mem stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits k)))
    (hk : ∀ m1 m2 (nd : Nat) (mc' : Int) (mv_mc : List String),
      nd = (if mc < 2 then (mc + 1).toNat else 0) →
      mc' = (if mc < 2 then mc + 1 else mc) →
      BlkMut s.mem m1 stBid (fun i => 5300 ≤ i ∧ i < 5304) →
      Sem.readVal prog.tags m1 stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits ((k + 1 : Nat) : Int))) →
      BlkMut m1 m2 stBid (fun i => 3008 + 4 * (k + 1) ≤ i ∧ i < 3008 + 4 * (k + 1) + 4) →
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (3008 + 4 * (k + 1))) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits nd)) →
      K { s with regs := (s.regs.set "max_code" (.int .i32 (BitVec.ofInt IntKind.i32.bits mc')) (.int .i32)).set
                           "node" (.int .i32 (BitVec.ofInt IntKind.i32.bits nd)) (.int .i32),
                 mem := m2 }
        ("node" :: mv_mc)
        [(stBid, Int64.ofNat (3008 + 4 * (k + 1)), 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.var "node")
        (.assign .eq (.index (.arrow (.var "s") "heap") (.incDec .preInc (.paren (.arrow (.var "s") "heap_len"))))
          (.paren (.cond (.binary .lt (.var "max_code") (.lit 2 .i32 .none .dec none))
            (.incDec .preInc (.var "max_code")) (.lit 0 .i32 .none .dec none))))) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  rw [vcExprDiscard_assign_var_mk, hnd_lu, vcDiscardAssignVarCont_some]
  rw [vcExprR_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_arrow_array htags hs_lu hsb fd_heap rfl (by decide) ?_
  dsimp only [CTy.unqual]
  refine vcR_stField_incDec_i32 (op := .preInc) (a := k) (a' := ((k + 1 : Nat) : Int))
    htags hs_lu hsb hsrw hssz hsba fd_heap_len rfl rfl (by decide) (by decide)
    (by dsimp only; omega) (by omega) (by omega) hhl_rd ?_
  intro m1 hbm1 hhl1
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm1.blkRel sblk hsb
  have hvi : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits ((k + 1 : Nat) : Int))) =
      some (.i32, ((k + 1 : Nat) : Int)) := by
    unfold Sem.valAsInt?; simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, bv32_ti_ofNat (n := k + 1) (by omega)]
  rw [hvi]
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m1 (.ptr stBid (Int64.ofNat 3008)) (.int .i32) ((k + 1 : Nat) : Int) =
      some (.ptr stBid (Int64.ofNat (3008 + 4 * (k + 1)))) := by
    unfold Sem.evalPtrAdd
    have hzf : ((((k + 1 : Nat) : Int) == 0) && cfg.allowAddZeroAny) = false := by
      have hne0 : (((k + 1 : Nat) : Int) == 0) = false := decide_eq_false (by omega)
      rw [hne0]; rfl
    simp only [hzf, Bool.false_eq_true, ↓reduceIte, hsb1, hsz4, bind, Option.bind, guard, pure, Pure.pure]
    rw [show (Int64.ofNat 3008).toInt = 3008 from rfl, hmeta1.sizeEq, show max (1 : Int) ((4 : Nat) : Int) = 4 by decide]
    have h1 : (0 : Int) ≤ 3008 + ((k + 1 : Nat) : Int) * 4 := by omega
    have h2 : 3008 + ((k + 1 : Nat) : Int) * 4 ≤ (sblk.size : Int) := by omega
    simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte]
    congr 2
    rw [show (3008 : Int) + ((k + 1 : Nat) : Int) * 4 = ((3008 + 4 * (k + 1) : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b _
  dsimp only; rw [hptrAdd]; dsimp only
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_var_mk, hmc_lu, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := mc) (b := 2) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
    (by unfold valIntNum; simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact bv32_ti_ofInt (by omega) (by omega))
    (by decide) (by omega) (by decide) ?_
  dsimp only [vcBranch, vcTruthy]
  have hba4 : sblk1.baseAddr.toNat % 4 = 0 := by rw [hmeta1.baseAddrEq]; omega
  by_cases hlt2 : mc < 2
  · rw [cmpOrd_lt_true hlt2, show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    let nd : Nat := (mc + 1).toNat
    have hnd_eq : (nd : Int) = mc + 1 := by omega
    refine vcR_var_incDec_i32 (op := .preInc) (a := mc) (a' := mc + 1)
      hmc_lu rfl (by omega) (by omega) ?_
    unfold vcAssignPlaceFinish; rw [hsz4]
    refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), ?_⟩
    dsimp only [Sem.assignOpToBin?]
    refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
    rw [← hnd_eq, bv32_cast_bv (by omega) (by omega)]
    obtain ⟨m2, hwr2, hbm2, hrd2⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .int .i32) (k := .i32)
      (off := 3008 + 4 * (k + 1)) (BitVec.ofInt IntKind.i32.bits nd) rfl rfl hsb1 (hmeta1.permEq.symm.trans hsrw) hba4
      (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by rw [hmeta1.sizeEq]; dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
    rw [hwr2]
    refine ⟨by decide, rfl, ?_⟩
    rw [hset_mc_nd, vcDiscardAssignStepCont_some]
    refine ⟨rfl, ?_⟩
    dsimp only [Sem.assignOpToBin?]
    refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
    rw [bv32_cast_bv (by omega) (by omega)]
    have hk1 := hk m1 m2 nd (mc + 1) ["max_code"] (by simp [nd, hlt2]) (by simp [hlt2]) hbm1 hhl1 hbm2 hrd2
    rw [← hnd_eq] at hk1
    exact hk1
  · rw [cmpOrd_lt_false hlt2, show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcExprR_lit_mk]
    unfold vcAssignPlaceFinish; rw [hsz4]
    refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), ?_⟩
    dsimp only [Sem.assignOpToBin?]
    refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
    change match Sem.writeVal m1 stBid (Int64.ofNat (3008 + 4 * (k + 1))) (.int .i32)
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat))) with
      | some m' => _
      | none => False
    obtain ⟨m2, hwr2, hbm2, hrd2⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .int .i32) (k := .i32)
      (off := 3008 + 4 * (k + 1)) (BitVec.ofInt IntKind.i32.bits (0 : Nat)) rfl rfl hsb1 (hmeta1.permEq.symm.trans hsrw) hba4
      (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by rw [hmeta1.sizeEq]; dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
    rw [hwr2]
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    rw [hnd_lu, vcDiscardAssignStepCont_some]
    refine ⟨rfl, ?_⟩
    dsimp only [Sem.assignOpToBin?]
    refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
    have hset_self : r.set "max_code" (.int .i32 (BitVec.ofInt IntKind.i32.bits mc)) (.int .i32) = r := by
      clear hs_lu hnd_lu hk hhl_rd hbm1 hhl1 hsb1 hmeta1 hwr2 hbm2 hrd2 hset_mc_nd
      induction r with
      | nil => cases hmc_lu
      | cons hd tl ih =>
        rcases hd with ⟨nm, v, ty⟩
        unfold RegEnv.lookup at hmc_lu
        unfold RegEnv.set
        by_cases he : (nm == "max_code") = true
        · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmc_lu ⊢
          rcases hmc_lu with ⟨rfl, rfl⟩
          have hnm : nm = "max_code" := beq_iff_eq.mp he
          subst hnm; rfl
        · have hne : (nm == "max_code") = false := Bool.eq_false_iff.mpr he
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmc_lu ⊢
          rw [ih hmc_lu hsb]
    have hk0 := hk m1 m2 0 mc [] (by simp [hlt2]) (by simp [hlt2]) hbm1 hhl1 hbm2 hrd2
    rw [hset_self] at hk0
    exact hk0

/-- Evaluate `s->heap[SMALLEST] = s->heap[s->heap_len--];` inside `pqremove`. -/
theorem vcD_heap1_write_popLast
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {len lastV : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs_lu : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hlen2 : 2 ≤ len) (hlen_le : len ≤ 286) (hlast_lt : lastV < 573)
    (hhl_rd : Sem.readVal prog.tags s.mem stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits len)))
    (hlast_rd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat (3008 + 4 * len)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits lastV)))
    (hk : ∀ m1 m2,
      BlkMut s.mem m1 stBid (fun i => 5300 ≤ i ∧ i < 5304) →
      Sem.readVal prog.tags m1 stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits ((len - 1 : Nat) : Int))) →
      BlkMut m1 m2 stBid (fun i => 3012 ≤ i ∧ i < 3016) →
      Sem.readVal prog.tags m2 stBid 3012 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits lastV)) →
      K { s with mem := m2 } [] [(stBid, 3012, 4), (stBid, 5300, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.index (.arrow (.var "s") "heap") (.lit 1 .i32 .none .dec none))
        (.index (.arrow (.var "s") "heap") (.incDec .postDec (.arrow (.var "s") "heap_len")))) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  rw [vcExprDiscard_assign_index_mk]
  refine vcExprL_arr_elem (baseOff := 3008) (idx := 1) (elemSz := 4) (el := .int .i32)
    hsz4 (by decide) hsb (by omega) (by omega)
    (vcExprR_arrow_array htags hs_lu hsb fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩) ?_
  dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_index_mk]
  refine vcExprR_arrow_array htags hs_lu hsb fd_heap rfl (by decide) ?_
  dsimp only [CTy.unqual]
  rw [vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hs_lu, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl_hl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "heap_len" =
      some (5300, .int .i32) := by
    unfold fieldLayout?; dsimp only [CTy.unqual]; rw [htags]
    exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_heap_len).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl_hl]; dsimp only
  unfold vcIncDecPlaceFinish
  rw [show Int64.ofInt ((0 : Int64).toInt + (5300 : Nat)) = (5300 : Int64) from rfl, hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hhl_rd]
  have hba4 : sblk.baseAddr.toNat % 4 = 0 := by omega
  obtain ⟨m1, hwr1, hbm1, hrd1⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .int .i32) (k := .i32)
    (off := 5300) (BitVec.ofInt IntKind.i32.bits ((len - 1 : Nat) : Int)) rfl rfl hsb hsrw hba4
    (by decide) (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  refine vcBin_i32_arith (a := len) (b := -1) (res := ((len - 1 : Nat) : Int))
    (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) (by decide)
    (by omega) (by decide) (by omega) ?_
  rw [show (Int64.ofNat 5300 : Int64) = 5300 from rfl] at hwr1 hrd1
  rw [hwr1]; dsimp only
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm1.blkRel sblk hsb
  have hvi : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits len)) = some (.i32, (len : Int)) := by
    unfold Sem.valAsInt?; simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, bv32_ti_ofNat (n := len) (by omega)]
  rw [hvi]
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m1 (.ptr stBid (Int64.ofNat 3008)) (.int .i32) (len : Int) =
      some (.ptr stBid (Int64.ofNat (3008 + 4 * len))) := by
    unfold Sem.evalPtrAdd
    have hzf : (((len : Int) == 0) && cfg.allowAddZeroAny) = false := by
      have hne0 : ((len : Int) == 0) = false := decide_eq_false (by omega)
      rw [hne0]; rfl
    simp only [hzf, Bool.false_eq_true, ↓reduceIte, hsb1, hsz4, bind, Option.bind, guard, pure, Pure.pure]
    rw [show (Int64.ofNat 3008).toInt = 3008 from rfl, hmeta1.sizeEq, show max (1 : Int) ((4 : Nat) : Int) = 4 by decide]
    have h1 : (0 : Int) ≤ 3008 + (len : Int) * 4 := by omega
    have h2 : 3008 + (len : Int) * 4 ≤ (sblk.size : Int) := by omega
    simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte]
    congr 2
    rw [show (3008 : Int) + (len : Int) * 4 = ((3008 + 4 * len : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b _
  dsimp only; rw [hptrAdd]
  unfold vcReadHeapPlace; dsimp only [CTy.unqual, isNonAggRvalTy]
  have hlast_m1 : Sem.readVal prog.tags m1 stBid (Int64.ofNat (3008 + 4 * len)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits lastV)) :=
    (hbm1.readVal_nat_unchanged hsb (by omega)
      (by rw [hsz4]; intro j hj; omega)).trans hlast_rd
  refine ⟨rfl, ⟨sblk1, hsb1⟩, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp; dsimp only
    rw [TreesBuild.int64_ofNat_toInt _ (by omega), show (5300 : Int64).toInt = 5300 from rfl, hsz4]
    exact Or.inr (Or.inr (by omega))
  rw [hlast_m1]
  unfold vcAssignPlaceFinish; rw [hsz4, show Int64.ofNat (3008 + 4 * 1) = (3012 : Int64) from rfl]
  refine ⟨⟨sblk1, hsb1⟩, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp; dsimp only
    exact Or.inr (Or.inr (by decide))
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
  rw [bv32_cast_bv (by omega) (by omega)]
  have hba4' : sblk1.baseAddr.toNat % 4 = 0 := by rw [hmeta1.baseAddrEq]; omega
  obtain ⟨m2, hwr2, hbm2, hrd2⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .int .i32) (k := .i32)
    (off := 3012) (BitVec.ofInt IntKind.i32.bits lastV) rfl rfl hsb1 (hmeta1.permEq.symm.trans hsrw) hba4'
    (by decide) (by rw [hmeta1.sizeEq]; dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  rw [show (Int64.ofNat 3012 : Int64) = 3012 from rfl] at hwr2 hrd2
  rw [hwr2]
  exact hk m1 m2 hbm1 hrd1 hbm2 hrd2

/-- Evaluate `s->heap[--(s->heap_max)] = rhsExpr;` (discard). -/
theorem vcD_heap_preDec_write
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {rhsExpr : CExpr} {stBid : BlockId} {sblk : Block} {hm valN : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs_lu : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hhm_pos : 1 ≤ hm) (hhm_le : hm ≤ 573) (hval_lt : valN < 573)
    (hhm_rd : Sem.readVal prog.tags s.mem stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hrhs : ∀ m1 sblk1,
      m1.blocks stBid = some sblk1 →
      BlkMut s.mem m1 stBid (fun i => 5304 ≤ i ∧ i < 5308) →
      vcExprR prog cfg contracts baseEnv { s with mem := m1 } [] [(stBid, 5304, 4)] rhsExpr
        fun rv _ s2 mv2 mh2 =>
          s2 = { s with mem := m1 } ∧ mv2 = [] ∧ mh2 = [(stBid, 5304, 4)] ∧
          rv = .int .i32 (BitVec.ofInt IntKind.i32.bits valN))
    (hk : ∀ m1 m2,
      BlkMut s.mem m1 stBid (fun i => 5304 ≤ i ∧ i < 5308) →
      Sem.readVal prog.tags m1 stBid 5304 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits ((hm - 1 : Nat) : Int))) →
      BlkMut m1 m2 stBid (fun i => 3008 + 4 * (hm - 1) ≤ i ∧ i < 3008 + 4 * (hm - 1) + 4) →
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (3008 + 4 * (hm - 1))) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits valN)) →
      K { s with mem := m2 } [] [(stBid, Int64.ofNat (3008 + 4 * (hm - 1)), 4), (stBid, 5304, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.index (.arrow (.var "s") "heap") (.incDec .preDec (.paren (.arrow (.var "s") "heap_max"))))
        rhsExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  rw [vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_arrow_array htags hs_lu hsb fd_heap rfl (by decide) ?_
  dsimp only [CTy.unqual]
  refine vcR_stField_incDec_i32 (op := .preDec) (a := hm) (a' := ((hm - 1 : Nat) : Int))
    htags hs_lu hsb hsrw hssz hsba fd_heap_max rfl rfl (by decide) (by decide)
    (by dsimp only; omega) (by omega) (by omega) hhm_rd ?_
  intro m1 hbm1 hhm1
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm1.blkRel sblk hsb
  have hvi : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits ((hm - 1 : Nat) : Int))) =
      some (.i32, ((hm - 1 : Nat) : Int)) := by
    unfold Sem.valAsInt?; simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, bv32_ti_ofNat (n := hm - 1) (by omega)]
  rw [hvi]
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m1 (.ptr stBid (Int64.ofNat 3008)) (.int .i32) ((hm - 1 : Nat) : Int) =
      some (.ptr stBid (Int64.ofNat (3008 + 4 * (hm - 1)))) := by
    unfold Sem.evalPtrAdd
    by_cases hz : ((((hm - 1 : Nat) : Int) == 0) && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]
      have h0 : hm - 1 = 0 := by simp at hz; omega
      rw [h0]
    · have hzf : ((((hm - 1 : Nat) : Int) == 0) && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, hsb1, hsz4, bind, Option.bind, guard, pure, Pure.pure]
      rw [show (Int64.ofNat 3008).toInt = 3008 from rfl, hmeta1.sizeEq, show max (1 : Int) ((4 : Nat) : Int) = 4 by decide]
      have h1 : (0 : Int) ≤ 3008 + ((hm - 1 : Nat) : Int) * 4 := by omega
      have h2 : 3008 + ((hm - 1 : Nat) : Int) * 4 ≤ (sblk.size : Int) := by omega
      simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte]
      congr 2
      rw [show (3008 : Int) + ((hm - 1 : Nat) : Int) * 4 = ((3008 + 4 * (hm - 1) : Nat) : Int) by omega]
      exact int64_ofInt_natCast_b _
  dsimp only; rw [hptrAdd]
  dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ (hrhs m1 sblk1 hsb1 hbm1)
  rintro rv _ s2 mv2 mh2 ⟨rfl, rfl, rfl, rfl⟩
  unfold vcAssignPlaceFinish; rw [hsz4]
  refine ⟨⟨sblk1, hsb1⟩, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp; dsimp only
    rw [TreesBuild.int64_ofNat_toInt _ (by omega), show (5304 : Int64).toInt = 5304 from rfl]
    exact Or.inr (Or.inr (by omega))
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
  rw [bv32_cast_bv (by omega) (by omega)]
  have hba4 : sblk1.baseAddr.toNat % 4 = 0 := by rw [hmeta1.baseAddrEq]; omega
  obtain ⟨m2, hwr2, hbm2, hrd2⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .int .i32) (k := .i32)
    (off := 3008 + 4 * (hm - 1)) (BitVec.ofInt IntKind.i32.bits valN) rfl rfl hsb1 (hmeta1.permEq.symm.trans hsrw) hba4
    (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
    (by rw [hmeta1.sizeEq]; dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  rw [hwr2]
  exact hk m1 m2 hbm1 hhm1 hbm2 hrd2

/-- Evaluate `tree[n].Dad = tree[m].Dad = (ush)node;` when `n ≠ m`. -/
theorem vcD_ctData_dad_chain
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {tOff nIdx mIdx nodeIdx : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (ht_lu : s.regs.lookup "tree" = some (.ptr stBid (Int64.ofNat tOff), .ptr ctDataCTy))
    (hn_lu : s.regs.lookup "n" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits nIdx), .int .i32))
    (hm_lu : s.regs.lookup "m" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits mIdx), .int .i32))
    (hnd_lu : s.regs.lookup "node" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits nodeIdx), .int .i32))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hsba : sblk.baseAddr.toNat % 8 = 0) (htoff_al : tOff % 2 = 0)
    (hn_b : tOff + 4 * nIdx + 4 ≤ sblk.size) (hm_b : tOff + 4 * mIdx + 4 ≤ sblk.size)
    (hn_lim : tOff + 4 * nIdx + 2 < 2 ^ 63) (hm_lim : tOff + 4 * mIdx + 2 < 2 ^ 63)
    (hn_lt : nIdx < 573) (hm_lt : mIdx < 573) (hnd_lt : nodeIdx < 65536)
    (hne_nm : nIdx ≠ mIdx)
    (hk : ∀ m1 m2,
      BlkMut s.mem m1 stBid (fun i => tOff + 4 * mIdx + 2 ≤ i ∧ i < tOff + 4 * mIdx + 4) →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tOff + 4 * mIdx + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 nodeIdx)) →
      BlkMut m1 m2 stBid (fun i => tOff + 4 * nIdx + 2 ≤ i ∧ i < tOff + 4 * nIdx + 4) →
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (tOff + 4 * nIdx + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 nodeIdx)) →
      K { s with mem := m2 } []
        [(stBid, Int64.ofNat (tOff + 4 * nIdx + 2), 2), (stBid, Int64.ofNat (tOff + 4 * mIdx + 2), 2)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.member (.member (.index (.var "tree") (.var "n")) "dl") "dad")
        (.assign .eq (.member (.member (.index (.var "tree") (.var "m")) "dl") "dad")
          (.cast (.typedef "ush" (.int .u16)) (.var "node")))) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [htags]; exact sizeofTy_ct_data_s
  have hsz2 : sizeofTy prog.tags (.typedef "ush" (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  rw [vcExprDiscard_assign_member_mk]
  refine vcExprL_ctData_field (baseOff := tOff) (idx := nIdx) (foff := 2) (el := ctDataCTy)
    htags rfl hsz_ct hsb (by omega) hn_lim (Or.inr ⟨rfl, Or.inr rfl, rfl⟩)
    (vcR_var ht_lu (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var hn_lu (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩) ?_
  dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_assign_member_mk]
  refine vcExprL_ctData_field (baseOff := tOff) (idx := mIdx) (foff := 2) (el := ctDataCTy)
    htags rfl hsz_ct hsb (by omega) hm_lim (Or.inr ⟨rfl, Or.inr rfl, rfl⟩)
    (vcR_var ht_lu (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var hm_lu (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩) ?_
  rw [vcExprR_cast_mk]
  refine vcR_var hnd_lu (by decide) Val.noConfusion ?_
  refine vcCast_int_pure rfl ?_
  have hbv_nd : BitVec.ofInt IntKind.u16.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits nodeIdx)) =
      BitVec.ofNat IntKind.u16.bits nodeIdx := by
    rw [bv32_valIntNum (by omega) (by omega)]; exact bv16_ofInt_natCast nodeIdx
  rw [hbv_nd]
  unfold vcAssignPlaceFinish; rw [hsz2]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
  have hbv_u16 : BitVec.ofInt IntKind.u16.bits (valIntNum .u16 (BitVec.ofNat IntKind.u16.bits nodeIdx)) =
      BitVec.ofNat 16 nodeIdx := by
    change BitVec.ofInt 16 (valIntNum .u16 (BitVec.ofNat 16 nodeIdx)) = BitVec.ofNat 16 nodeIdx
    rw [u16_valIntNum hnd_lt]; exact bv16_ofInt_natCast nodeIdx
  rw [hbv_u16]
  have hba2 : sblk.baseAddr.toNat % 2 = 0 := by omega
  obtain ⟨m1, hwr1, hbm1, hrd1⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .typedef "ush" (.int .u16))
    (k := .u16) (off := tOff + 4 * mIdx + 2) (BitVec.ofNat 16 nodeIdx) rfl rfl hsb hsrw hba2
    (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
    (by dsimp only [IntKind.bytes, IntKind.bits]; omega) hm_lim
  rw [hwr1]; dsimp only
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm1.blkRel sblk hsb
  refine ⟨⟨sblk1, hsb1⟩, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    dsimp only
    rw [TreesBuild.int64_ofNat_toInt _ hn_lim, TreesBuild.int64_ofNat_toInt _ hm_lim]
    by_cases hlt : mIdx < nIdx
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
  have hbv_u16' : BitVec.ofInt IntKind.u16.bits (valIntNum .u16 (BitVec.ofNat 16 nodeIdx)) =
      BitVec.ofNat 16 nodeIdx := by
    change BitVec.ofInt 16 (valIntNum .u16 (BitVec.ofNat 16 nodeIdx)) = BitVec.ofNat 16 nodeIdx
    rw [u16_valIntNum hnd_lt]; exact bv16_ofInt_natCast nodeIdx
  rw [hbv_u16']
  have hba2' : sblk1.baseAddr.toNat % 2 = 0 := by rw [hmeta1.baseAddrEq]; omega
  obtain ⟨m2, hwr2, hbm2, hrd2⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .typedef "ush" (.int .u16))
    (k := .u16) (off := tOff + 4 * nIdx + 2) (BitVec.ofNat 16 nodeIdx) rfl rfl hsb1 (hmeta1.permEq.symm.trans hsrw) hba2'
    (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
    (by rw [hmeta1.sizeEq]; dsimp only [IntKind.bytes, IntKind.bits]; omega) hn_lim
  rw [hwr2]
  exact hk m1 m2 hbm1 hrd1 hbm2 hrd2

/-- Evaluate `s->heap[SMALLEST] = node++;` in Loop 3. -/
theorem vcD_heap1_write_nodePostInc
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {nodeIdx : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs_lu : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hnd_lu : s.regs.lookup "node" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits nodeIdx), .int .i32))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hnd_lt : nodeIdx < 573)
    (hk : ∀ m',
      BlkMut s.mem m' stBid (fun i => 3012 ≤ i ∧ i < 3016) →
      Sem.readVal prog.tags m' stBid 3012 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits nodeIdx)) →
      K { s with regs := s.regs.set "node" (.int .i32 (BitVec.ofInt IntKind.i32.bits ((nodeIdx + 1 : Nat) : Int))) (.int .i32),
                 mem := m' }
        ["node"] [(stBid, 3012, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.index (.arrow (.var "s") "heap") (.lit 1 .i32 .none .dec none))
        (.incDec .postInc (.var "node"))) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  rw [vcExprDiscard_assign_index_mk]
  refine vcExprL_arr_elem (baseOff := 3008) (idx := 1) (elemSz := 4) (el := .int .i32)
    hsz4 (by decide) hsb (by omega) (by omega)
    (vcExprR_arrow_array htags hs_lu hsb fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩) ?_
  dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcR_var_incDec_i32 (op := .postInc) (a := nodeIdx) (a' := ((nodeIdx + 1 : Nat) : Int))
    hnd_lu (by dsimp only; omega) (by omega) (by omega) ?_
  unfold vcAssignPlaceFinish; rw [hsz4, show Int64.ofNat (3008 + 4 * 1) = (3012 : Int64) from rfl]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
  rw [bv32_cast_bv (by omega) (by omega)]
  have hba4 : sblk.baseAddr.toNat % 4 = 0 := by omega
  obtain ⟨m', hwr, hbm, hrd⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .int .i32) (k := .i32)
    (off := 3012) (BitVec.ofInt IntKind.i32.bits nodeIdx) rfl rfl hsb hsrw hba4
    (by decide) (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  rw [show (Int64.ofNat 3012 : Int64) = 3012 from rfl] at hwr hrd
  rw [hwr]
  exact hk m' hbm hrd

/-- Reusable call combinator for `pqdownheap(s, tree, idxExpr);` inside `build_tree`. -/
theorem vcD_call_pqdownheap
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {contracts : ContractEnv}
    {s : SymState} {idxExpr : CExpr}
    {stBid : BlockId} {sblk : Block} {tk : TreeKind} {k0 heapLen treeN : Nat}
    {H0 freq dep : Nat → Nat} {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fpq : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_pqdownheap (PqdownheapPre prog) (PqdownheapPost prog))
    (hctr : contracts "pqdownheap" = some fpq.spec.toCallContract)
    (hstk : s.stack = [])
    (hlu_none : s.regs.lookup "pqdownheap" = none)
    (hs_lu : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (ht_lu : s.regs.lookup "tree" = some (.ptr stBid (Int64.ofNat tk.treeOff), .ptr ctDataCTy))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (htreeN_le : treeN ≤ tk.treeCap)
    (hk1 : 1 ≤ k0) (hk_le : k0 ≤ heapLen) (hlen_le : heapLen ≤ 286)
    (hhl_rd : Sem.readVal prog.tags s.mem stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits heapLen)))
    (hH0_rd : ∀ i, 1 ≤ i → i ≤ heapLen → H0 i < treeN ∧
      Sem.readVal prog.tags s.mem stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H0 i))))
    (hfreq_rd : ∀ u < treeN, freq u < 65536 ∧
      Sem.readVal prog.tags s.mem stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq u))))
    (hdep_rd : ∀ u < treeN, dep u < 256 ∧
      Sem.readVal prog.tags s.mem stBid (Int64.ofNat (5308 + u)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (dep u))))
    (hok : HeapOK (smallerNat freq dep) H0 heapLen k0)
    (hidx : vcExprR prog zlibPointerConfig contracts gEnv s [] [] idxExpr fun iv ity s1 mv1 mh1 =>
      iv = .int .i32 (BitVec.ofInt IntKind.i32.bits k0) ∧ ity = .int .i32 ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hk : ∀ m' H1,
      BlkMut s.mem m' stBid (fun off => ∃ i, 1 ≤ i ∧ i ≤ heapLen ∧ 3008 + 4 * i ≤ off ∧ off < 3008 + 4 * i + 4) →
      PermOn H1 H0 heapLen →
      HeapOK (smallerNat freq dep) H1 heapLen (k0 - 1) →
      (∀ i, 1 ≤ i → i ≤ heapLen → H1 i < treeN ∧
        Sem.readVal prog.tags m' stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H1 i)))) →
      K { s with mem := m' } [] []) :
    vcExprDiscard prog zlibPointerConfig contracts gEnv s [] []
      (.call (.var "pqdownheap") [.var "s", .var "tree", idxExpr]) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hstk hlu_none hs_lu ht_lu hsb hhl_rd hH0_rd hfreq_rd hdep_rd hidx hk
  subst hstk
  have htk_b := tk.bounds
  have hL : L_CODES = 286 := rfl
  rw [vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hlu_none rfl (by decide) (by decide) h.prog_fnProtos_pqdownheap ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨fpq.sym_eq, fpq.retTy_eq.symm, by rw [fpq.paramTys_eq], fpq.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcR_var hs_lu (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk]
  refine vcR_var ht_lu (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_mono ?_ hidx
  rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco : Sem.coerceCallArgs m fpq.spec.paramTys fpq.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
       (.ptr stBid (Int64.ofNat tk.treeOff), .ptr ctDataCTy),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits k0), .int .i32)] =
      some [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.treeOff),
            .int .i32 (BitVec.ofInt IntKind.i32.bits k0)] := by
    unfold Sem.coerceCallArgs
    rw [fpq.paramTys_eq, fpq.variadic_eq]
    dsimp only [treesTU_fn_pqdownheap, List.map, List.length, guard,
      List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux,
      Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast,
      bind, Option.bind, pure, Pure.pure]
    simp only [beq_self_eq_true, ↓reduceIte, show IntKind.i32.signed = true from rfl,
      Bool.false_eq_true, BitVec.ofInt_toInt]
  rw [hco]; dsimp only; rw [fpq.pre_eq]
  refine ⟨⟨stBid, stBid, tk.treeOff, k0, heapLen, treeN, sblk, sblk, H0, freq, dep,
    rfl, hsb, hsrw, hssz, hsba, hsb, htk_b.2.2.2.1, by omega, by omega, by omega,
    fun _ => by omega, hk1, hk_le, by omega, hhl_rd, hH0_rd, hfreq_rd, hdep_rd, hok⟩, ?_⟩
  intro rv m' os' hpost
  rw [fpq.post_eq] at hpost
  rcases hpost with ⟨rfl, rfl, stBid', tBid', tOff', k0', heapLen', treeN',
    H0', H1, freq', dep', harg, htoff', htreeN', hk1', hk_le', hlen_le',
    hhl', hH0', hfr', hdp', hbm, hperm, hok', hH1⟩
  injection harg with h1 t1; injection t1 with h2 t2; injection t2 with h3 _
  injection h1 with hsb_eq _; subst stBid'
  injection h2 with htb_eq hoff_eq; subst tBid'
  have htOff_eq : tOff' = tk.treeOff := by
    have hoff_i := congrArg Int64.toInt hoff_eq
    rw [TreesBuild.int64_ofNat_toInt tOff' htoff', TreesBuild.int64_ofNat_toInt tk.treeOff (by omega)] at hoff_i
    omega
  subst tOff'
  injection h3 with _ hk_bv
  have hk_eq : k0' = k0 := by
    have hti := congrArg BitVec.toInt hk_bv
    rw [hL] at hlen_le'
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  subst k0'
  have hlen_eq : heapLen' = heapLen := by
    have heq := hhl'.symm.trans hhl_rd
    injection heq with hv; injection hv with _ hbv
    have hti := congrArg BitVec.toInt hbv
    rw [hL] at hlen_le'
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  subst heapLen'
  have hH0_eq : ∀ i, 1 ≤ i → i ≤ heapLen → H0' i = H0 i := by
    intro i hi1 hi2
    have := (hH0' i hi1 hi2).1; have := (hH0_rd i hi1 hi2).1
    have heq := (hH0' i hi1 hi2).2.symm.trans (hH0_rd i hi1 hi2).2
    injection heq with hv; injection hv with _ hbv
    have hti := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  have hperm0 : PermOn H1 H0 heapLen := by
    obtain ⟨σ, hr, hi, he⟩ := hperm
    exact ⟨σ, hr, hi, fun i a b => (he i a b).trans (hH0_eq _ (hr i a b).1 (hr i a b).2)⟩
  have hH1_lt : ∀ i, 1 ≤ i → i ≤ heapLen → H1 i < treeN := by
    intro i hi1 hi2
    obtain ⟨σ, hr, _, he⟩ := hperm0
    rw [he i hi1 hi2]; exact (hH0_rd _ (hr i hi1 hi2).1 (hr i hi1 hi2).2).1
  have hok0 : HeapOK (smallerNat freq dep) H1 heapLen (k0 - 1) := by
    intro c hc2 hcl hcp
    have hp_lt := hH1_lt (c / 2) (by omega) (by omega)
    have hc_lt := hH1_lt c (by omega) hcl
    have hp_lt' := (hH1 (c / 2) (by omega) (by omega)).1
    have hc_lt' := (hH1 c (by omega) hcl).1
    have hfp : freq' (H1 (c / 2)) = freq (H1 (c / 2)) := by
      have heq := (hfr' _ hp_lt').2.symm.trans (hfreq_rd _ hp_lt).2
      injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (hfr' _ hp_lt').1, Nat.mod_eq_of_lt (hfreq_rd _ hp_lt).1] at htn; exact htn
    have hfc : freq' (H1 c) = freq (H1 c) := by
      have heq := (hfr' _ hc_lt').2.symm.trans (hfreq_rd _ hc_lt).2
      injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (hfr' _ hc_lt').1, Nat.mod_eq_of_lt (hfreq_rd _ hc_lt).1] at htn; exact htn
    have hdp_eq : dep' (H1 (c / 2)) = dep (H1 (c / 2)) := by
      have heq := (hdp' _ hp_lt').2.symm.trans (hdep_rd _ hp_lt).2
      injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (hdp' _ hp_lt').1, Nat.mod_eq_of_lt (hdep_rd _ hp_lt).1] at htn; exact htn
    have hdc_eq : dep' (H1 c) = dep (H1 c) := by
      have heq := (hdp' _ hc_lt').2.symm.trans (hdep_rd _ hc_lt).2
      injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (hdp' _ hc_lt').1, Nat.mod_eq_of_lt (hdep_rd _ hc_lt).1] at htn; exact htn
    have hsm := hok' c hc2 hcl hcp
    simpa [smallerNat, hfp, hfc, hdp_eq, hdc_eq] using hsm
  exact hk m' H1 hbm hperm0 hok0 (fun i hi1 hi2 => ⟨hH1_lt i hi1 hi2, (hH1 i hi1 hi2).2⟩)

/-! ## 2. Pure `MergeState`, `PShape` Construction, & Dummy-Leaf Exact Cancellation -/

/-- Pure partition & creation-order invariant of `build_tree`'s Loop 3 after `a` merges (`0 ≤ a ≤ K - 1`). -/
structure MergeState (tk : TreeKind) (maxCode : Nat) (freq1 : Nat → Nat)
    (K a : Nat) (Hcur Hhi : Nat → Nat) : Prop where
  K2 : 2 ≤ K
  Kle : K ≤ tk.elems
  mc_lt : maxCode < tk.elems
  a_le : a ≤ K - 1
  cur_inj : ∀ i i', 1 ≤ i → i ≤ K - a → 1 ≤ i' → i' ≤ K - a → Hcur i = Hcur i' → i = i'
  hi_inj : ∀ q q', 573 - 2 * a ≤ q → q < 573 → 573 - 2 * a ≤ q' → q' < 573 → Hhi q = Hhi q' → q = q'
  disj : ∀ i q, 1 ≤ i → i ≤ K - a → 573 - 2 * a ≤ q → q < 573 → Hcur i ≠ Hhi q
  active_iff : ∀ u,
    ((∃ i, 1 ≤ i ∧ i ≤ K - a ∧ Hcur i = u) ∨ (∃ q, 573 - 2 * a ≤ q ∧ q < 573 ∧ Hhi q = u)) ↔
      ((u ≤ maxCode ∧ freq1 u ≠ 0) ∨ (tk.elems ≤ u ∧ u < tk.elems + a))
  hi_bound : ∀ q, 573 - 2 * a ≤ q → q < 573 →
    Hhi q ≤ maxCode ∨ (tk.elems ≤ Hhi q ∧ q < 571 - 2 * (Hhi q - tk.elems))
  root_at_end : a = K - 1 → Hcur 1 = tk.elems + K - 2

theorem MergeState.cur_lt {tk : TreeKind} {maxCode : Nat} {freq1 : Nat → Nat}
    {K a : Nat} {Hcur Hhi : Nat → Nat} (ms : MergeState tk maxCode freq1 K a Hcur Hhi)
    {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ K - a) : Hcur i < tk.elems + a := by
  have hmc := ms.mc_lt
  rcases (ms.active_iff (Hcur i)).mp (Or.inl ⟨i, hi1, hi2, rfl⟩) with h1 | h1 <;> omega

theorem mergeState_init {tk : TreeKind} {maxCode K : Nat} {freq1 H1 H2 : Nat → Nat}
    (hK2 : 2 ≤ K) (hKle : K ≤ tk.elems) (hmc : maxCode < tk.elems)
    (hH1_inj : ∀ i i', 1 ≤ i → i ≤ K → 1 ≤ i' → i' ≤ K → H1 i = H1 i' → i = i')
    (hH1_iff : ∀ u, (∃ i, 1 ≤ i ∧ i ≤ K ∧ H1 i = u) ↔ (u ≤ maxCode ∧ freq1 u ≠ 0))
    (hperm : PermOn H2 H1 K) :
    MergeState tk maxCode freq1 K 0 H2 (fun _ => 0) := by
  obtain ⟨σ, hσr, hσi, hσe⟩ := hperm
  refine ⟨hK2, hKle, hmc, by omega, ?_, ?_, ?_, ?_, ?_, fun hc => by omega⟩
  · intro i i' a b c d heq
    rw [Nat.sub_zero] at b d
    rw [hσe i a b, hσe i' c d] at heq
    exact hσi i i' a b c d (hH1_inj _ _ (hσr i a b).1 (hσr i a b).2 (hσr i' c d).1 (hσr i' c d).2 heq)
  · intro q _ hq1 hq2 _; omega
  · intro i q _ _ hq1 hq2; omega
  · intro u
    constructor
    · rintro (⟨i, hi1, hi2, rfl⟩ | ⟨q, hq1, hq2, _⟩)
      · rw [Nat.sub_zero] at hi2
        exact Or.inl ((hH1_iff (H2 i)).mp ⟨σ i, (hσr i hi1 hi2).1, (hσr i hi1 hi2).2, (hσe i hi1 hi2).symm⟩)
      · omega
    · rintro (h1 | h2)
      · obtain ⟨j, hj1, hj2, rfl⟩ := (hH1_iff u).mpr h1
        obtain ⟨i, hi1, hi2, heq⟩ := PermOn.preimage ⟨σ, hσr, hσi, hσe⟩ j hj1 hj2
        exact Or.inl ⟨i, hi1, by omega, heq⟩
      · omega
  · intro q hq1 hq2; omega

theorem PermOn.inj_of_inj {H' H : Nat → Nat} {len : Nat}
    (hp : PermOn H' H len)
    (hinj : ∀ i i', 1 ≤ i → i ≤ len → 1 ≤ i' → i' ≤ len → H i = H i' → i = i') :
    ∀ i i', 1 ≤ i → i ≤ len → 1 ≤ i' → i' ≤ len → H' i = H' i' → i = i' := by
  obtain ⟨σ, hr, hi, he⟩ := hp
  intro i i' a b c d heq
  rw [he i a b, he i' c d] at heq
  exact hi i i' a b c d (hinj _ _ (hr i a b).1 (hr i a b).2 (hr i' c d).1 (hr i' c d).2 heq)

theorem PermOn.mem_iff {H' H : Nat → Nat} {len u : Nat} (hp : PermOn H' H len) :
    (∃ i, 1 ≤ i ∧ i ≤ len ∧ H' i = u) ↔ (∃ i, 1 ≤ i ∧ i ≤ len ∧ H i = u) := by
  constructor
  · rintro ⟨i, hi1, hi2, rfl⟩
    obtain ⟨σ, hr, _, he⟩ := hp
    exact ⟨σ i, (hr i hi1 hi2).1, (hr i hi1 hi2).2, (he i hi1 hi2).symm⟩
  · rintro ⟨j, hj1, hj2, rfl⟩
    exact PermOn.preimage hp j hj1 hj2

theorem heapOK_replace_root {key : Nat → Nat → Bool} {H H' : Nat → Nat} {len len' : Nat}
    (hok : HeapOK key H len 0) (hle : len' ≤ len)
    (heq : ∀ i, 2 ≤ i → i ≤ len' → H' i = H i) :
    HeapOK key H' len' 1 := by
  intro c hc2 hcl hcp
  rw [heq (c / 2) (by omega) (by omega), heq c (by omega) hcl]
  exact hok c hc2 (by omega) (by omega)

theorem mergeState_step {tk : TreeKind} {maxCode : Nat} {freq1 : Nat → Nat}
    {K a : Nat} {Hcur Hhi Hmid Hnext : Nat → Nat}
    (ms : MergeState tk maxCode freq1 K a Hcur Hhi)
    (ha_lt : a < K - 1)
    (hp1 : PermOn Hmid (fun i => if i = 1 then Hcur (K - a) else Hcur i) (K - a - 1))
    (hp2 : PermOn Hnext (fun i => if i = 1 then tk.elems + a else Hmid i) (K - a - 1)) :
    Hcur 1 ≠ Hmid 1 ∧
    (∀ i, 1 ≤ i → i ≤ K - a - 1 → Hmid i < tk.elems + a) ∧
    MergeState tk maxCode freq1 K (a + 1) Hnext
      (fun q => if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q) := by
  have htk_b := tk.bounds
  have hK2 := ms.K2; have hKle := ms.Kle; have hmc := ms.mc_lt
  let len := K - a
  have hlen2 : 2 ≤ len := by omega
  let Hpop1 : Nat → Nat := fun i => if i = 1 then Hcur len else Hcur i
  have hpop1_iff : ∀ u, (∃ i, 1 ≤ i ∧ i ≤ len - 1 ∧ Hpop1 i = u) ↔
      (∃ j, 2 ≤ j ∧ j ≤ len ∧ Hcur j = u) := by
    intro u; constructor
    · rintro ⟨i, hi1, hi2, rfl⟩
      by_cases e : i = 1
      · subst e; exact ⟨len, by omega, Nat.le_refl _, rfl⟩
      · exact ⟨i, by omega, by omega, by simp [Hpop1, e]⟩
    · rintro ⟨j, hj2, hjl, rfl⟩
      by_cases e : j = len
      · subst e; exact ⟨1, Nat.le_refl _, by omega, by simp [Hpop1]⟩
      · exact ⟨j, by omega, by omega, by simp [Hpop1, show j ≠ 1 by omega]⟩
  have hpop1_inj : ∀ i i', 1 ≤ i → i ≤ len - 1 → 1 ≤ i' → i' ≤ len - 1 → Hpop1 i = Hpop1 i' → i = i' := by
    intro i i' a1 b1 c1 d1 heq
    dsimp only [Hpop1] at heq
    by_cases e1 : i = 1 <;> by_cases e2 : i' = 1
    · omega
    · subst e1; simp only [↓reduceIte, e2] at heq
      have := ms.cur_inj len i' (by omega) (Nat.le_refl _) c1 (by omega) heq; omega
    · subst e2; simp only [e1, ↓reduceIte] at heq
      have := ms.cur_inj i len a1 (by omega) (by omega) (Nat.le_refl _) heq; omega
    · simp only [e1, e2, ↓reduceIte] at heq
      exact ms.cur_inj i i' a1 (by omega) c1 (by omega) heq
  have hmid_inj := PermOn.inj_of_inj hp1 hpop1_inj
  have hmid_iff : ∀ u, (∃ i, 1 ≤ i ∧ i ≤ len - 1 ∧ Hmid i = u) ↔
      (∃ j, 2 ≤ j ∧ j ≤ len ∧ Hcur j = u) := fun u => (PermOn.mem_iff hp1).trans (hpop1_iff u)
  have hne_nm : Hcur 1 ≠ Hmid 1 := by
    intro heq
    obtain ⟨j, hj2, hjl, hj_eq⟩ := (hmid_iff (Hmid 1)).mp ⟨1, Nat.le_refl _, by omega, rfl⟩
    have := ms.cur_inj 1 j (Nat.le_refl _) (by omega) (by omega) hjl (heq.trans hj_eq.symm)
    omega
  have hmid_lt : ∀ i, 1 ≤ i → i ≤ len - 1 → Hmid i < tk.elems + a := by
    intro i hi1 hi2
    obtain ⟨j, hj2, hjl, heq⟩ := (hmid_iff (Hmid i)).mp ⟨i, hi1, hi2, rfl⟩
    rw [← heq]; exact ms.cur_lt (by omega) hjl
  let Hpop2 : Nat → Nat := fun i => if i = 1 then tk.elems + a else Hmid i
  have hpop2_inj : ∀ i i', 1 ≤ i → i ≤ len - 1 → 1 ≤ i' → i' ≤ len - 1 → Hpop2 i = Hpop2 i' → i = i' := by
    intro i i' a1 b1 c1 d1 heq
    dsimp only [Hpop2] at heq
    by_cases e1 : i = 1 <;> by_cases e2 : i' = 1
    · omega
    · subst e1; simp only [↓reduceIte, e2] at heq; have := hmid_lt i' c1 d1; omega
    · subst e2; simp only [e1, ↓reduceIte] at heq; have := hmid_lt i a1 b1; omega
    · simp only [e1, e2, ↓reduceIte] at heq; exact hmid_inj i i' a1 b1 c1 d1 heq
  have hnext_inj := PermOn.inj_of_inj hp2 hpop2_inj
  have hnext_iff : ∀ u, (∃ i, 1 ≤ i ∧ i ≤ len - 1 ∧ Hnext i = u) ↔
      (u = tk.elems + a ∨ ∃ i, 2 ≤ i ∧ i ≤ len - 1 ∧ Hmid i = u) := by
    intro u; rw [PermOn.mem_iff hp2]
    constructor
    · rintro ⟨i, hi1, hi2, rfl⟩
      by_cases e : i = 1
      · subst e; exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, hi2, by simp [e]⟩
    · rintro (rfl | ⟨i, hi2, hil, rfl⟩)
      · exact ⟨1, Nat.le_refl _, by omega, rfl⟩
      · exact ⟨i, by omega, hil, by simp [show i ≠ 1 by omega]⟩
  have hlen_sub : K - (a + 1) = len - 1 := by omega
  let Hhi' : Nat → Nat := fun q => if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q
  have hm_not_cur1 : ∀ i, 2 ≤ i → i ≤ len - 1 → Hmid i ≠ Hcur 1 := by
    intro i hi2 hil heq
    obtain ⟨j, hj2, hjl, hj_eq⟩ := (hmid_iff (Hmid i)).mp ⟨i, by omega, hil, rfl⟩
    have := ms.cur_inj j 1 (by omega) hjl (Nat.le_refl _) (by omega) (hj_eq.trans heq)
    omega
  have hn_not_hi : ∀ q, 573 - 2 * a ≤ q → q < 573 → Hcur 1 ≠ Hhi q :=
    fun q hq1 hq2 => ms.disj 1 q (Nat.le_refl _) (by omega) hq1 hq2
  have hm_not_hi : ∀ q, 573 - 2 * a ≤ q → q < 573 → Hmid 1 ≠ Hhi q := by
    intro q hq1 hq2
    obtain ⟨j, hj2, hjl, hj_eq⟩ := (hmid_iff (Hmid 1)).mp ⟨1, Nat.le_refl _, by omega, rfl⟩
    rw [← hj_eq]; exact ms.disj j q (by omega) hjl hq1 hq2
  refine ⟨hne_nm, hmid_lt, hK2, hKle, hmc, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' a1 b1 c1 d1 heq
    rw [hlen_sub] at b1 d1; exact hnext_inj i i' a1 b1 c1 d1 heq
  · intro q q' hq1 hq2 hq1' hq2' heq
    by_cases eq1 : q = 572 - 2 * a <;> by_cases eq2 : q = 571 - 2 * a <;>
      by_cases eq1' : q' = 572 - 2 * a <;> by_cases eq2' : q' = 571 - 2 * a
    all_goals try simp only [eq1, ↓reduceIte] at heq
    all_goals try simp only [eq2, ↓reduceIte] at heq
    all_goals try simp only [eq1', ↓reduceIte] at heq
    all_goals try simp only [eq2', ↓reduceIte] at heq
    all_goals try omega
    · exact absurd heq (hn_not_hi q' (by omega) hq2')
    · exact absurd heq (hm_not_hi q' (by omega) hq2')
    · exact absurd heq.symm (hn_not_hi q (by omega) hq2)
    · exact absurd heq.symm (hm_not_hi q (by omega) hq2)
    · exact ms.hi_inj q q' (by omega) hq2 (by omega) hq2' heq
  · intro i q hi1 hi2 hq1 hq2 heq
    rw [hlen_sub] at hi2
    rcases (hnext_iff (Hnext i)).mp ⟨i, hi1, hi2, rfl⟩ with hnd | ⟨k, hk2, hkl, hk_eq⟩
    · by_cases eq1 : q = 572 - 2 * a
      · simp only [eq1, ↓reduceIte] at heq; have := ms.cur_lt (i := 1) (Nat.le_refl _) (by omega); omega
      · simp only [eq1, ↓reduceIte] at heq
        by_cases eq2 : q = 571 - 2 * a
        · simp only [eq2, ↓reduceIte] at heq; have := hmid_lt 1 (Nat.le_refl _) (by omega); omega
        · simp only [eq2, ↓reduceIte] at heq
          rcases (ms.active_iff (Hhi q)).mp (Or.inr ⟨q, by omega, hq2, rfl⟩) with h1 | h1 <;> omega
    · rw [← hk_eq] at heq
      obtain ⟨j, hj2, hjl, hj_eq⟩ := (hmid_iff (Hmid k)).mp ⟨k, by omega, hkl, rfl⟩
      by_cases eq1 : q = 572 - 2 * a
      · simp only [eq1, ↓reduceIte] at heq; exact hm_not_cur1 k hk2 hkl heq
      · simp only [eq1, ↓reduceIte] at heq
        by_cases eq2 : q = 571 - 2 * a
        · simp only [eq2, ↓reduceIte] at heq
          have := hmid_inj k 1 (by omega) hkl (Nat.le_refl _) (by omega) heq; omega
        · simp only [eq2, ↓reduceIte] at heq
          exact ms.disj j q (by omega) hjl (by omega) hq2 (hj_eq.trans heq)
  · intro u
    rw [hlen_sub]
    constructor
    · rintro (h1 | ⟨q, hq1, hq2, rfl⟩)
      · rcases (hnext_iff u).mp h1 with rfl | ⟨k, hk2, hkl, rfl⟩
        · exact Or.inr ⟨by omega, by omega⟩
        · obtain ⟨j, hj2, hjl, hj_eq⟩ := (hmid_iff (Hmid k)).mp ⟨k, by omega, hkl, rfl⟩
          rcases (ms.active_iff (Hmid k)).mp (Or.inl ⟨j, by omega, hjl, hj_eq⟩) with hL | hR
          · exact Or.inl hL
          · exact Or.inr ⟨hR.1, by omega⟩
      · by_cases eq1 : q = 572 - 2 * a
        · simp only [eq1, ↓reduceIte]
          rcases (ms.active_iff (Hcur 1)).mp (Or.inl ⟨1, Nat.le_refl _, by omega, rfl⟩) with hL | hR
          · exact Or.inl hL
          · exact Or.inr ⟨hR.1, by omega⟩
        · simp only [eq1, ↓reduceIte]
          by_cases eq2 : q = 571 - 2 * a
          · simp only [eq2, ↓reduceIte]
            obtain ⟨j, hj2, hjl, hj_eq⟩ := (hmid_iff (Hmid 1)).mp ⟨1, Nat.le_refl _, by omega, rfl⟩
            rcases (ms.active_iff (Hmid 1)).mp (Or.inl ⟨j, by omega, hjl, hj_eq⟩) with hL | hR
            · exact Or.inl hL
            · exact Or.inr ⟨hR.1, by omega⟩
          · simp only [eq2, ↓reduceIte]
            rcases (ms.active_iff (Hhi q)).mp (Or.inr ⟨q, by omega, hq2, rfl⟩) with hL | hR
            · exact Or.inl hL
            · exact Or.inr ⟨hR.1, by omega⟩
    · intro hact
      by_cases hnd : u = tk.elems + a
      · subst hnd; exact Or.inl ((hnext_iff _).mpr (Or.inl rfl))
      · have hprev : (u ≤ maxCode ∧ freq1 u ≠ 0) ∨ (tk.elems ≤ u ∧ u < tk.elems + a) := by
          rcases hact with hL | hR
          · exact Or.inl hL
          · exact Or.inr ⟨hR.1, by omega⟩
        rcases (ms.active_iff u).mpr hprev with ⟨j, hj1, hjl, rfl⟩ | ⟨q, hq1, hq2, rfl⟩
        · by_cases ej1 : j = 1
          · subst ej1; exact Or.inr ⟨572 - 2 * a, by omega, by omega, by simp⟩
          · obtain ⟨k, hk1, hkl, hk_eq⟩ := (hmid_iff (Hcur j)).mpr ⟨j, by omega, hjl, rfl⟩
            by_cases ek1 : k = 1
            · subst ek1
              exact Or.inr ⟨571 - 2 * a, by omega, by omega, by simp [show 571 - 2 * a ≠ 572 - 2 * a by omega, hk_eq]⟩
            · exact Or.inl ((hnext_iff (Hcur j)).mpr (Or.inr ⟨k, by omega, hkl, hk_eq⟩))
        · exact Or.inr ⟨q, by omega, hq2, by simp [show q ≠ 572 - 2 * a by omega, show q ≠ 571 - 2 * a by omega]⟩
  · intro q hq1 hq2
    by_cases eq1 : q = 572 - 2 * a
    · simp only [eq1, ↓reduceIte]
      rcases (ms.active_iff (Hcur 1)).mp (Or.inl ⟨1, Nat.le_refl _, by omega, rfl⟩) with hL | hR
      · exact Or.inl hL.1
      · exact Or.inr ⟨hR.1, by omega⟩
    · simp only [eq1, ↓reduceIte]
      by_cases eq2 : q = 571 - 2 * a
      · simp only [eq2, ↓reduceIte]
        obtain ⟨j, hj2, hjl, hj_eq⟩ := (hmid_iff (Hmid 1)).mp ⟨1, Nat.le_refl _, by omega, rfl⟩
        rcases (ms.active_iff (Hmid 1)).mp (Or.inl ⟨j, by omega, hjl, hj_eq⟩) with hL | hR
        · exact Or.inl hL.1
        · exact Or.inr ⟨hR.1, by omega⟩
      · simp only [eq2, ↓reduceIte]; exact ms.hi_bound q (by omega) hq2
  · intro hend
    have hlen1 : len - 1 = 1 := by omega
    obtain ⟨σ, hσr, _, hσe⟩ := hp2
    have hσ1 : σ 1 = 1 := by have := hσr 1 (Nat.le_refl _) (by omega); omega
    rw [hσe 1 (Nat.le_refl _) (by omega), hσ1]
    simp only [↓reduceIte]; omega

theorem mergeState_to_pshape {tk : TreeKind} {maxCode : Nat} {freq1 : Nat → Nat}
    {K : Nat} {Hcur Hhi : Nat → Nat}
    (ms : MergeState tk maxCode freq1 K (K - 1) Hcur Hhi) :
    let J := K - 1
    let hm := 573 - 2 * J - 1
    let Hfinal := fun q => if q = hm then Hcur 1 else Hhi q
    PShape Hfinal hm J tk.elems maxCode ∧
    (∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ Hfinal q = i) ↔ freq1 i ≠ 0) := by
  intro J hm Hfinal
  have htk_b := tk.bounds
  have hK2 := ms.K2; have hKle := ms.Kle; have hmc := ms.mc_lt
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hroot_val : Hcur 1 = tk.elems + J - 1 := by
    have := ms.root_at_end rfl; omega
  have hhm_eq : hm + 2 * J + 1 = HEAP_SIZE := by rw [hH_sz]; omega
  refine ⟨⟨hhm_eq, by omega, hmc, ?_, ?_, by simp [Hfinal, hroot_val], ?_⟩, ?_⟩
  · intro q q' hq1 hq2 hq1' hq2' heq
    rw [hH_sz] at hq2 hq2'
    dsimp only [Hfinal] at heq
    by_cases e1 : q = hm <;> by_cases e2 : q' = hm
    · omega
    · subst e1; simp only [↓reduceIte, e2] at heq
      exfalso; exact ms.disj 1 q' (Nat.le_refl _) (by omega) (by omega) hq2' heq
    · subst e2; simp only [e1, ↓reduceIte] at heq
      exfalso; exact ms.disj 1 q (Nat.le_refl _) (by omega) (by omega) hq2 heq.symm
    · simp only [e1, e2, ↓reduceIte] at heq
      exact ms.hi_inj q q' (by omega) hq2 (by omega) hq2' heq
  · intro q hq1 hq2
    rw [hH_sz] at hq2
    dsimp only [Hfinal]
    by_cases e : q = hm
    · simp only [e, ↓reduceIte, hroot_val]; exact Or.inr ⟨by omega, by omega⟩
    · simp only [e, ↓reduceIte]
      rcases (ms.active_iff (Hhi q)).mp (Or.inr ⟨q, by omega, hq2, rfl⟩) with hL | hR
      · exact Or.inl hL.1
      · exact Or.inr hR
  · intro j hj
    by_cases ej : j = J - 1
    · subst ej; exact ⟨hm, Nat.le_refl _, by omega, by simp [Hfinal, hroot_val]; omega⟩
    · rcases (ms.active_iff (tk.elems + j)).mpr (Or.inr ⟨by omega, by omega⟩) with ⟨i, hi1, hi2, hi_eq⟩ | ⟨q, hq1, hq2, hq_eq⟩
      · have hi_eq1 : i = 1 := by omega
        subst hi_eq1; rw [hroot_val] at hi_eq; omega
      · refine ⟨q, by omega, ?_, by simp [Hfinal, show q ≠ hm by omega, hq_eq]⟩
        rcases ms.hi_bound q hq1 hq2 with hL | hR
        · omega
        · rw [hq_eq, Nat.add_sub_cancel_left] at hR; exact hR.2
  · intro i hi
    rw [hH_sz]
    constructor
    · rintro ⟨q, hq1, hq2, hq_eq⟩
      dsimp only [Hfinal] at hq_eq
      rw [ite_eq_right (by omega)] at hq_eq
      rcases (ms.active_iff i).mp (Or.inr ⟨q, by omega, hq2, hq_eq⟩) with hL | hR
      · exact hL.2
      · omega
    · intro hnz
      rcases (ms.active_iff i).mpr (Or.inl ⟨hi, hnz⟩) with ⟨k, hk1, hk2, hk_eq⟩ | ⟨q, hq1, hq2, hq_eq⟩
      · have hk_eq1 : k = 1 := by omega
        subst hk_eq1; rw [hroot_val] at hk_eq; omega
      · exact ⟨q, by omega, hq2, by simp [Hfinal, show q ≠ hm by omega, hq_eq]⟩

/-- When `J = 1` (`K = 2`), `gen_bitlen` has `ovfC = 0` and assigns length `1` to both active leaves. -/
theorem lenFinal_eq_one_of_J1 {tk : TreeKind} {hm maxCode : Nat} {H cl lenFinal : Nat → Nat}
    (hS : PShape H hm 1 tk.elems maxCode) (hC : Clamped H hm 1 tk.elems tk.maxLen cl)
    (hov0 : ovfC H hm 1 tk.elems tk.maxLen cl = 0 →
      ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) → lenFinal i = cl i)
    (hlen_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenFinal i) :
    ∀ i ≤ maxCode, 1 ≤ lenFinal i → lenFinal i = 1 := by
  have hml7 := TreeKind.maxLen_ge_7 tk
  have hm_eq := hS.hm_eq
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hdad_zero : ∀ k < 2, cl (dadP tk.elems (hm + 1 + k)) = 0 := by
    intro k hk
    rw [hS.dadP_eq k (by omega), show (2 * 1 - 1 - k) / 2 = 0 by omega, Nat.add_zero]
    have hroot : H hm = tk.elems := by have := hS.root; omega
    rw [← hroot, hC.root]
  have hovf_z : ovfC H hm 1 tk.elems tk.maxLen cl = 0 := by
    unfold ovfC
    exact rs_eq_zero (fun k hk => by rw [hdad_zero k hk, ite_eq_right (by omega)])
  intro i hi hpos
  obtain ⟨q, hq1, hq2, hq_eq⟩ := (hlen_iff i hi).mpr hpos
  rw [hov0 hovf_z i hi ⟨q, hq1, hq2, hq_eq⟩, ← hq_eq]
  have hk_lt : q - (hm + 1) < 2 := by omega
  have hstep := hC.step (q - (hm + 1)) hk_lt
  have hdz := hdad_zero (q - (hm + 1)) hk_lt
  rw [show hm + 1 + (q - (hm + 1)) = q by omega] at hstep hdz
  rw [hstep, hdz]; omega

/-- Exact 64-bit modular cancellation of `0`, `1`, or `2` dummy leaves in `opt_len` and `static_len`. -/
theorem dummy_cancel_opt_static {tk : TreeKind} {maxCode : Nat}
    {freq0 freq1 lenFinal : Nat → Nat} {D : Nat → Bool} {optLen0 staticLen0 : BitVec 64}
    (hmc : maxCode < tk.elems)
    (hfreq1 : ∀ i < tk.elems, freq1 i = if D i then 1 else freq0 i)
    (hD_prop : ∀ i < tk.elems, D i = true → i ≤ maxCode ∧ i < 3 ∧ freq0 i = 0)
    (hhi_zero : ∀ i, maxCode < i → i < tk.elems → freq0 i = 0 ∧ D i = false)
    (hlen_iff : ∀ i ≤ maxCode, freq1 i ≠ 0 ↔ 1 ≤ lenFinal i)
    (hdummy_len1 : (∃ i < tk.elems, D i = true) → ∀ i ≤ maxCode, 1 ≤ lenFinal i → lenFinal i = 1) :
    (optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems) +
      rs64 (fun i => if 1 ≤ lenFinal i then
        BitVec.ofNat 64 (freq1 i) * BitVec.ofNat 64 (lenFinal i + tk.extraFn i) else 0#64) (maxCode + 1) =
    optLen0 + rs64 (fun i => BitVec.ofNat 64 (freq0 i) * BitVec.ofNat 64 (lenFinal i + tk.extraFn i)) tk.elems ∧
    (staticLen0 - if tk.hasStatic then
        rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64) +
      (if tk.hasStatic then rs64 (fun i => if 1 ≤ lenFinal i then
        BitVec.ofNat 64 (freq1 i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64) (maxCode + 1) else 0#64) =
    staticLen0 + (if tk.hasStatic then
      rs64 (fun i => BitVec.ofNat 64 (freq0 i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i)) tk.elems else 0#64) := by
  have hsplit_eq : tk.elems = (maxCode + 1) + (tk.elems - (maxCode + 1)) := by omega
  have hD_tail : rs64 (fun i => if D (maxCode + 1 + i) then 1#64 else 0#64) (tk.elems - (maxCode + 1)) = 0#64 :=
    rs64_eq_zero (fun i hi => by rw [(hhi_zero (maxCode + 1 + i) (by omega) (by omega)).2]; rfl)
  have hD_st_tail : rs64 (fun i => if D (maxCode + 1 + i) then BitVec.ofNat 64 (tk.staticLenFn (maxCode + 1 + i)) else 0#64)
      (tk.elems - (maxCode + 1)) = 0#64 :=
    rs64_eq_zero (fun i hi => by rw [(hhi_zero (maxCode + 1 + i) (by omega) (by omega)).2]; rfl)
  have hf0_opt_tail : rs64 (fun i => BitVec.ofNat 64 (freq0 (maxCode + 1 + i)) *
      BitVec.ofNat 64 (lenFinal (maxCode + 1 + i) + tk.extraFn (maxCode + 1 + i))) (tk.elems - (maxCode + 1)) = 0#64 :=
    rs64_eq_zero (fun i hi => by rw [(hhi_zero (maxCode + 1 + i) (by omega) (by omega)).1]; simp)
  have hf0_st_tail : rs64 (fun i => BitVec.ofNat 64 (freq0 (maxCode + 1 + i)) *
      BitVec.ofNat 64 (tk.staticLenFn (maxCode + 1 + i) + tk.extraFn (maxCode + 1 + i))) (tk.elems - (maxCode + 1)) = 0#64 :=
    rs64_eq_zero (fun i hi => by rw [(hhi_zero (maxCode + 1 + i) (by omega) (by omega)).1]; simp)
  have hopt_pt : rs64 (fun i => if 1 ≤ lenFinal i then
        BitVec.ofNat 64 (freq1 i) * BitVec.ofNat 64 (lenFinal i + tk.extraFn i) else 0#64) (maxCode + 1) =
      rs64 (fun i => if D i then 1#64 else 0#64) (maxCode + 1) +
      rs64 (fun i => BitVec.ofNat 64 (freq0 i) * BitVec.ofNat 64 (lenFinal i + tk.extraFn i)) (maxCode + 1) := by
    rw [← rs64_add]
    apply rs64_congr; intro i hi
    have hi_el : i < tk.elems := by omega
    rw [hfreq1 i hi_el]
    cases hDi : D i
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
      by_cases hnz : freq0 i = 0
      · have hnl : ¬ (1 ≤ lenFinal i) := fun h1 => by
          have hf1 := (hlen_iff i (by omega)).mpr h1
          rw [hfreq1 i hi_el, hDi] at hf1; exact hf1 hnz
        rw [ite_eq_right hnl, hnz]; simp
      · have hpos : 1 ≤ lenFinal i := (hlen_iff i (by omega)).mp (by simpa [hfreq1 i hi_el, hDi] using hnz)
        rw [ite_eq_left hpos]
    · simp only [↓reduceIte]
      have ⟨_, hi3, hf0z⟩ := hD_prop i hi_el hDi
      have hpos : 1 ≤ lenFinal i := (hlen_iff i (by omega)).mp (by simp [hfreq1 i hi_el, hDi])
      have hl1 : lenFinal i = 1 := hdummy_len1 ⟨i, hi_el, hDi⟩ i (by omega) hpos
      rw [ite_eq_left hpos, hl1, tk.extra_dummy_zero hi3, hf0z]; simp
  have hst_pt : rs64 (fun i => if 1 ≤ lenFinal i then
        BitVec.ofNat 64 (freq1 i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64) (maxCode + 1) =
      rs64 (fun i => if D i then BitVec.ofNat 64 (tk.staticLenFn i) else 0#64) (maxCode + 1) +
      rs64 (fun i => BitVec.ofNat 64 (freq0 i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i)) (maxCode + 1) := by
    rw [← rs64_add]
    apply rs64_congr; intro i hi
    have hi_el : i < tk.elems := by omega
    rw [hfreq1 i hi_el]
    cases hDi : D i
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
      by_cases hnz : freq0 i = 0
      · have hnl : ¬ (1 ≤ lenFinal i) := fun h1 => by
          have hf1 := (hlen_iff i (by omega)).mpr h1
          rw [hfreq1 i hi_el, hDi] at hf1; exact hf1 hnz
        rw [ite_eq_right hnl, hnz]; simp
      · have hpos : 1 ≤ lenFinal i := (hlen_iff i (by omega)).mp (by simpa [hfreq1 i hi_el, hDi] using hnz)
        rw [ite_eq_left hpos]
    · simp only [↓reduceIte]
      have ⟨_, hi3, hf0z⟩ := hD_prop i hi_el hDi
      have hpos : 1 ≤ lenFinal i := (hlen_iff i (by omega)).mp (by simp [hfreq1 i hi_el, hDi])
      rw [ite_eq_left hpos, tk.extra_dummy_zero hi3, hf0z, Nat.add_zero]; simp
  constructor
  · conv => lhs; arg 1; arg 2; rw [hsplit_eq, rs64_split, hD_tail, BitVec.add_zero]
    conv => rhs; arg 2; rw [hsplit_eq, rs64_split, hf0_opt_tail, BitVec.add_zero]
    rw [hopt_pt]; bv_omega
  · cases tk.hasStatic
    · simp
    · simp only [↓reduceIte]
      conv => lhs; arg 1; arg 2; rw [hsplit_eq, rs64_split, hD_st_tail, BitVec.add_zero]
      conv => rhs; arg 2; rw [hsplit_eq, rs64_split, hf0_st_tail, BitVec.add_zero]
      rw [hst_pt]; bv_omega

/-! ## 3. `BuildTreePre`, `BuildTreePost`, & Loop Annotations (`btLoop0Ann`–`btLoop3Ann`) -/

def BuildTreeModByte (tk : TreeKind) (off : Nat) : Prop :=
  (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨
  (tk.descOff + 8 ≤ off ∧ off < tk.descOff + 12) ∨
  (2976 ≤ off ∧ off < 5881) ∨
  (5912 ≤ off ∧ off < 5928)

def BuildTreePre (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (stBid : BlockId) (sblk : Block) (tk : TreeKind)
    (freq0 : Nat → Nat) (optLen0 staticLen0 : BitVec 64),
    args = [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    TreeDescMemOk prog m stBid tk ∧
    Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0) ∧
    Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
    (∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq0 i)))) ∧
    (∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
    (∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags m stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))

def BuildTreePost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (stBid : BlockId) (tk : TreeKind) (maxCode hm : Nat)
    (freq0 lenFinal : Nat → Nat) (optLen0 staticLen0 : BitVec 64),
    args = [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] ∧
    Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0) ∧
    Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
    (∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq0 i)))) ∧
    BlkMut m m' stBid (BuildTreeModByte tk) ∧
    1 ≤ maxCode ∧ maxCode < tk.elems ∧
    2 ≤ hm ∧ hm < 573 ∧
    Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) ∧
    Sem.readVal prog.tags m' stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) ∧
    Sem.readVal prog.tags m' stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) ∧
    (∀ i < tk.elems, lenFinal i ≤ tk.maxLen ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFinal i)))) ∧
    (∀ i, maxCode < i → i < tk.elems → freq0 i = 0 ∧ lenFinal i = 0) ∧
    (∀ i < tk.elems, freq0 i ≠ 0 → 1 ≤ lenFinal i) ∧
    (∀ i ≤ maxCode, lenFinal i ≠ 0 →
      ∃ c : Nat, c < 2 ^ lenFinal i ∧
        Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c))) ∧
    (∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
    (∀ b < 16, ∃ bv : BitVec 16,
      Sem.readVal prog.tags m' stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) = some (.int .u16 bv)) ∧
    (∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags m' stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv)) ∧
    Sem.readVal prog.tags m' stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        BitVec.ofNat 64 (freq0 i) * BitVec.ofNat 64 (lenFinal i + tk.extraFn i)) tk.elems)) ∧
    Sem.readVal prog.tags m' stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        BitVec.ofNat 64 (freq0 i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i)) tk.elems else 0#64)) ∧
    -- Huffman optimality (gap `0`) of the final lengths when no `gen_bitlen` overflow can occur
    (tk.maxLen = 15 → rs freq0 tk.elems < 2584 →
      ∀ alt : Nat → Nat, (∀ i < tk.elems, 1 ≤ alt i ∧ alt i ≤ 16) →
        rs (fun i => 2 ^ (16 - alt i)) tk.elems ≤ 2 ^ 16 →
        rs (fun i => freq0 i * lenFinal i) tk.elems ≤ rs (fun i => freq0 i * alt i) tk.elems) ∧
    -- length-limited near-optimality (gap `2 Σ freq`) in general (overflow repair allowed)
    (tk.maxLen = 15 → rs freq0 tk.elems < 65536 →
      ∀ alt : Nat → Nat, (∀ i < tk.elems, 1 ≤ alt i ∧ alt i ≤ 16) →
        rs (fun i => 2 ^ (16 - alt i)) tk.elems ≤ 2 ^ 16 →
        rs (fun i => freq0 i * lenFinal i) tk.elems ≤
          rs (fun i => freq0 i * alt i) tk.elems + 2 * rs freq0 tk.elems) ∧
    -- Kraft inequality of the nonzero final lengths (scale `2 ^ 15`)
    rs (fun i => if lenFinal i = 0 then 0 else 2 ^ (15 - lenFinal i)) tk.elems ≤ 2 ^ 15 ∧
    -- named tree facts (dummies; Fibonacci depth / weight bounds below the overflow threshold; non-empty)
    Zlib.Proof.Math.HuffFib.HfFacts tk.maxLen tk.elems freq0 lenFinal ∧
    -- pure model of the final lengths for any `max_length` (overflow repair included)
    (rs freq0 tk.elems < 65536 → Zlib.Proof.Math.HuffFib.HfLimModel tk.maxLen tk.elems freq0 lenFinal)

def btLoop0Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid : BlockId) (sblk : Block) (tk : TreeKind) (n K0 : Nat) (mc0 : Int)
      (freq0 H0 : Nat → Nat) (stVal : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      n ≤ tk.elems ∧ meas = tk.elems - n ∧ K0 ≤ n ∧
      s0.regs = buildTreeRegs stBid tk stVal .undef .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) .undef ∧
      s1.regs = buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      (∀ i < tk.elems, freq0 i < 65536 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq0 i)))) ∧
      ((K0 = 0 ∧ mc0 = -1) ∨
       (1 ≤ K0 ∧ 0 ≤ mc0 ∧ mc0 < (n : Int) ∧ H0 K0 = mc0.toNat ∧
        (∀ i, 1 ≤ i → i ≤ K0 → H0 i ≤ mc0.toNat))) ∧
      (∀ i, 1 ≤ i → i ≤ K0 → H0 i < n) ∧
      (∀ i i', 1 ≤ i → i < i' → i' ≤ K0 → H0 i < H0 i') ∧
      (∀ u < n, (∃ i, 1 ≤ i ∧ i ≤ K0 ∧ H0 i = u) ↔ freq0 u ≠ 0) ∧
      BlkMut s0.mem s1.mem stBid (fun off =>
        (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (2976 ≤ off ∧ off < 5881)) ∧
      Sem.readVal prog.tags s1.mem stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits K0)) ∧
      Sem.readVal prog.tags s1.mem stBid 5304 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)) ∧
      (∀ i, 1 ≤ i → i ≤ K0 →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H0 i))) ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (5308 + H0 i)) (.int .u8) =
          some (.int .u8 0#8)) ∧
      (∀ u < n, freq0 u = 0 →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) =
          some (.int .u16 0#16)) ∧
      (∀ i < tk.elems,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq0 i)))) ∧
      (∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
      (∀ i < 573, ∃ dv : BitVec 8,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
  meas := fun s =>
    match s.regs.lookup "elems", s.regs.lookup "n" with
    | some (.int .i32 bve, _), some (.int .i32 bvn, _) => bve.toInt.toNat - bvn.toInt.toNat
    | _, _ => 0 }

def btLoop1Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid : BlockId) (sblk : Block) (tk : TreeKind) (K0 k : Nat) (mc0 mc : Int)
      (freq0 freq1 H1 : Nat → Nat) (D : Nat → Bool) (optLen0 staticLen0 : BitVec 64)
      (stVal r_node : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      K0 ≤ k ∧ k ≤ tk.elems ∧ meas = 2 - k ∧
      (stVal = .null ∨ ∃ b off, stVal = .ptr b off) ∧
      (match tk.hasStatic with
       | false => stVal = .null
       | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ s0.mem.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
           4 * tk.elems ≤ stBlk.size ∧
           ∀ i < tk.elems, Sem.readVal prog.tags s0.mem stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
             some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i)))) ∧
      s0.regs = buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef ∧
      s1.regs = buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc)) r_node ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      Sem.readVal prog.tags s0.mem stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits K0)) ∧
      Sem.readVal prog.tags s0.mem stBid 5912 (.int .u64) = some (.int .u64 optLen0) ∧
      Sem.readVal prog.tags s0.mem stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
      (∀ i < tk.elems, freq0 i < 65536 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq0 i)))) ∧
      (2 ≤ K0 → k = K0 ∧ mc = mc0 ∧ (∀ u, D u = false)) ∧
      (K0 < 2 → k ≤ 2) ∧
      ((k = 0 ∧ mc = -1) ∨
       (1 ≤ k ∧ 0 ≤ mc ∧ mc < (tk.elems : Int) ∧ (2 ≤ k → 1 ≤ mc) ∧
        (∀ i, 1 ≤ i → i ≤ k → H1 i ≤ mc.toNat) ∧
        (∃ i, 1 ≤ i ∧ i ≤ k ∧ H1 i = mc.toNat))) ∧
      (∀ i i', 1 ≤ i → i ≤ k → 1 ≤ i' → i' ≤ k → H1 i = H1 i' → i = i') ∧
      (∀ u < tk.elems, (∃ i, 1 ≤ i ∧ i ≤ k ∧ H1 i = u) ↔ (freq0 u ≠ 0 ∨ D u = true)) ∧
      (∀ u, D u = true → u < 3 ∧ freq0 u = 0) ∧
      (∀ u < tk.elems, freq1 u = if D u then 1 else freq0 u) ∧
      BlkMut s0.mem s1.mem stBid (BuildTreeModByte tk) ∧
      Sem.readVal prog.tags s1.mem stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) ∧
      Sem.readVal prog.tags s1.mem stBid 5304 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)) ∧
      (∀ i, 1 ≤ i → i ≤ k →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H1 i))) ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (5308 + H1 i)) (.int .u8) =
          some (.int .u8 0#8)) ∧
      (∀ u < tk.elems, freq1 u = 0 →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) =
          some (.int .u16 0#16)) ∧
      (∀ i < tk.elems, freq1 i < 65536 ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq1 i)))) ∧
      (∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
      (∀ i < 573, ∃ dv : BitVec 8,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv)) ∧
      Sem.readVal prog.tags s1.mem stBid 5912 (.int .u64) =
        some (.int .u64 (optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems)) ∧
      Sem.readVal prog.tags s1.mem stBid 5920 (.int .u64) =
        some (.int .u64 (staticLen0 - if tk.hasStatic then
          rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64))
  meas := fun s =>
    match s.regs.lookup "s" with
    | some (.ptr stBid _, _) =>
      match Sem.readVal prog.tags s.mem stBid 5300 (.int .i32) with
      | some (.int .i32 bvl) => 2 - bvl.toInt.toNat
      | _ => 0
    | _ => 0 }

def btLoop2Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid : BlockId) (sblk : Block) (tk : TreeKind) (K maxCode n : Nat)
      (H1 H2 freq1 dep1 : Nat → Nat) (stVal r_nd0 : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      2 ≤ K ∧ K ≤ tk.elems ∧ 1 ≤ maxCode ∧ maxCode < tk.elems ∧
      n ≤ K / 2 ∧ meas = n ∧
      s0.regs = buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) r_nd0 ∧
      s1.regs = buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) r_nd0 ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      Sem.readVal prog.tags s0.mem stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits K)) ∧
      (∀ i, 1 ≤ i → i ≤ K → H1 i < tk.elems ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H1 i)))) ∧
      (∀ u < tk.elems, freq1 u < 65536 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq1 u)))) ∧
      (∀ u < tk.elems, dep1 u < 256 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (5308 + u)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 (dep1 u)))) ∧
      BlkMut s0.mem s1.mem stBid (fun off => 3008 ≤ off ∧ off < 5300) ∧
      PermOn H2 H1 K ∧
      HeapOK (smallerNat freq1 dep1) H2 K n ∧
      (∀ i, 1 ≤ i → i ≤ K → H2 i < tk.elems ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H2 i))))
  meas := fun s =>
    match s.regs.lookup "n" with
    | some (.int .i32 bvn, _) => bvn.toInt.toNat
    | _ => 0 }

def btLoop3Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid : BlockId) (sblk : Block) (tk : TreeKind) (K maxCode a : Nat)
      (freq1 freqCur depCur Hcur Hhi : Nat → Nat) (stVal r_n r_m : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      2 ≤ K ∧ K ≤ tk.elems ∧ 1 ≤ maxCode ∧ maxCode < tk.elems ∧
      a < K - 1 ∧ meas = K - 1 - a ∧
      s0.regs = buildTreeRegs stBid tk stVal (.int .i32 0) .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems)) ∧
      s1.regs = buildTreeRegs stBid tk stVal r_n r_m
        (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + a))) ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      Sem.readVal prog.tags s0.mem stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits K)) ∧
      (∀ u < tk.elems, freq1 u < 65536 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq1 u)))) ∧
      MergeState tk maxCode freq1 K a Hcur Hhi ∧
      HeapOK (smallerNat freqCur depCur) Hcur (K - a) 0 ∧
      BlkMut s0.mem s1.mem stBid (fun off =>
        (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (3008 ≤ off ∧ off < 5881)) ∧
      Sem.readVal prog.tags s1.mem stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (K - a))) ∧
      Sem.readVal prog.tags s1.mem stBid 5304 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (573 - 2 * a))) ∧
      (∀ i, 1 ≤ i → i ≤ K - a →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur i)))) ∧
      (∀ q, 573 - 2 * a ≤ q → q < 573 →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hhi q))) ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * Hhi q + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q)))) ∧
      (∀ u < tk.elems, freq1 u = 0 →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) =
          some (.int .u16 0#16)) ∧
      (∀ u < tk.elems + a, freqCur u < 65536 ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freqCur u)))) ∧
      (∀ u < tk.elems, freqCur u = freq1 u) ∧
      (∀ u < tk.elems + a, depCur u < 256 ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (5308 + u)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 (depCur u)))) ∧
      (∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
      (∀ i < 573, ∃ dv : BitVec 8,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv)) ∧
      MergeHist tk.elems maxCode K a freqCur Hcur Hhi
  meas := fun s =>
    match s.regs.lookup "s" with
    | some (.ptr stBid _, _) =>
      match Sem.readVal prog.tags s.mem stBid 5300 (.int .i32) with
      | some (.int .i32 bvl) => bvl.toInt.toNat - 1
      | _ => 0
    | _ => 0 }

def buildTreeAnn (prog : Prog) : AnnStmt :=
  annotateCStmt { loops := loopAt4 (btLoop0Ann prog) (btLoop1Ann prog) (btLoop2Ann prog) (btLoop3Ann prog) }
    treesTU_fn_build_tree.body

theorem buildTreeAnn_erase (prog : Prog) :
    (buildTreeAnn prog).erase = treesTU_fn_build_tree.body :=
  erase_annotateCStmt _ _

def buildTreeStmts (prog : Prog) : List AnnStmt :=
  match buildTreeAnn prog with
  | .block ss => ss
  | _ => []

end Zlib.Proof.TreesBuildTreeSetup
