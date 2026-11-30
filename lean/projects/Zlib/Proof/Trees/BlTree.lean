import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup
import Zlib.Proof.Trees.BitlenRepair
import Zlib.Proof.Trees.Bitlen
import Zlib.Proof.Trees.BuildTreeSetup
import Zlib.Proof.Trees.BuildTree
import Zlib.Proof.Trees.Scan

/-!
# `build_bl_tree` Verification (`Zlib.Proof.TreesBlTree`)

Proves `buildBlTreeSpec : FrozenCallSpec` for `build_bl_tree` (`Zlib/Code/trees.c.lean:372–386`),
connecting two `scan_tree` calls (`dyn_ltree`, `dyn_dtree`), `build_tree(&s->bl_desc)`,
the `bl_order` descending scan (`3 ≤ max_blindex ≤ 18`), and exact 64-bit `s->opt_len`
header bit accounting (`rleTotalBits`).
-/

namespace Zlib.Proof.TreesBlTree

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBitlenRepair Zlib.Proof.TreesBitlen
  Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesBuildTree Zlib.Proof.TreesScan

set_option maxRecDepth 4096

/-! ## 1. Reusable `deflate_state` Embedded Tree/Descriptor VC Combinators -/

theorem blkMut_libGlobalsOk_of_rw {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {bid : BlockId} {P : Nat → Prop} {s0 : Block}
    (hs0 : m.blocks bid = some s0) (hrw : s0.perm = .rw)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (h : BlkMut m m' bid P) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  refine LocalEffect.to_libGlobalsOk hlib (h.to_localEffect (os := os) hs0)
    (fun x hm0x hne => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => False.elim hf⟩)
  intro heq; subst x
  rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
  have hro0 := hlib.2.1.1 bid blk0 hblk0 hne
  have hinit := (hlib.2.2.roGlobals bid hm0x hne).trans hblk0
  rw [hs0, Option.some.injEq] at hinit; subst hinit
  rw [hrw] at hro0; cases hro0.1

theorem vcCast_ptr_self {m : Mem} {el : CTy} {b : BlockId} {off : Int64} {K : Val → CTy → Prop}
    (hk : K (.ptr b off) (.ptr el)) :
    vcCast m (.ptr el) (.ptr b off) K :=
  vcCast_of_castVal rfl hk

/-- Evaluate `(ct_data *)sVar->fld` on an embedded `ct_data_s` array of `internal_state`. -/
theorem vcExprR_cast_stTree
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar fld : String} {stBid : BlockId} {sblk : Block}
    {fd : FieldDesc} {arrN : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk)
    (hfd : internalStateSchema.field? fld = some fd)
    (harr : fd.ty = .array (.structTy "ct_data_s") (some arrN))
    (hsz_lt : fd.off < 2 ^ 63)
    (hk : K (.ptr stBid (Int64.ofNat fd.off)) (.ptr ctDataCTy) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.cast (.ptr ctDataCTy) (.arrow (.var sVar) fld)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_cast_mk]
  exact vcExprR_arrow_array htags hlook hb hfd harr hsz_lt (vcCast_ptr_self hk)

/-- Evaluate `sVar->descFld` as an L-value (`l_desc`, `d_desc`, `bl_desc`). -/
theorem vcExprL_stDesc
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar descFld : String} {stBid : BlockId} {fd : FieldDesc}
    {K : BlockId → Int64 → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hfd : internalStateSchema.field? descFld = some fd)
    (hk : K stBid (Int64.ofNat fd.off) fd.ty s [] []) :
    vcExprL prog cfg contracts baseEnv s [] [] (.arrow (.var sVar) descFld) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl_d : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) descFld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty descFld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl_d]; dsimp only
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  rw [hoff_eq]; exact hk

/-- Evaluate `sVar->descFld.max_code` as an R-value (`i32`). -/
theorem vcExprR_stDesc_maxCode
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar descFld : String} {stBid : BlockId} {sblk : Block}
    {fd : FieldDesc} {v : BV32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk)
    (hfd : internalStateSchema.field? descFld = some fd)
    (hdesc_ty : fd.ty = .structTy "tree_desc_s")
    (hlim : fd.off + 8 < 2 ^ 63)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat (fd.off + 8)) (.int .i32) = some (.int .i32 v))
    (hk : K (.int .i32 v) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.member (.arrow (.var sVar) descFld) "max_code") K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb hrd
  rw [vcExprR_member_mk]
  refine vcExprL_stDesc htags hlook hfd ?_
  rw [hdesc_ty]
  have hfd_mc : treeDescSchema.field? "max_code" = some ⟨"max_code", 8, .int .i32, 4, 4⟩ := rfl
  have hfl_mc : fieldLayout? prog.tags (.structTy "tree_desc_s") "max_code" = some (8, .int .i32) := by
    rw [htags]; exact treeDescLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem hfd_mc).1
  rw [hfl_mc]; dsimp only
  have hoff_eq : Int64.ofInt ((Int64.ofNat fd.off).toInt + (8 : Nat)) = Int64.ofNat (fd.off + 8) := by
    rw [int64_ofNat_toInt (by omega),
      show (fd.off : Int) + (8 : Nat) = ((fd.off + 8 : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b (fd.off + 8)
  rw [hoff_eq]; unfold vcReadHeapPlace; dsimp only [CTy.unqual, CTy.decay]
  exact ⟨rfl, ⟨sblk, hb⟩, (fun _ hp => by cases hp), by rw [hrd]; exact hk⟩

/-! ## 2. Contract & Loop Annotation for `build_bl_tree` -/

def BuildBlTreeModByte (maxL maxD : Nat) (off : Nat) : Prop :=
  (212 + 4 * (maxL + 1) + 2 ≤ off ∧ off < 212 + 4 * (maxL + 1) + 4) ∨
  (2504 + 4 * (maxD + 1) + 2 ≤ off ∧ off < 2504 + 4 * (maxD + 1) + 4) ∨
  BuildTreeModByte .bl off

def BuildBlTreePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (stBid : BlockId) (sblk : Block) (maxL maxD : Nat)
    (lLen dLen : Nat → Nat) (optLen0 staticLen0 : BitVec 64),
    args = [.ptr stBid 0] ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    TreeDescMemOk prog m stBid .bl ∧
    256 ≤ maxL ∧ maxL < 286 ∧ 1 ≤ maxD ∧ maxD < 30 ∧
    1 ≤ lLen 256 ∧
    Sem.readVal prog.tags m stBid 2912 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxL)) ∧
    Sem.readVal prog.tags m stBid 2936 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxD)) ∧
    Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0) ∧
    Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
    (∀ i ≤ maxL, lLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i)))) ∧
    (∃ fcL dlL : BitVec 16,
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * (maxL + 1))) (.int .u16) = some (.int .u16 fcL) ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * (maxL + 1) + 2)) (.int .u16) = some (.int .u16 dlL)) ∧
    (∀ i ≤ maxD, dLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i)))) ∧
    (∃ fcD dlD : BitVec 16,
      Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * (maxD + 1))) (.int .u16) = some (.int .u16 fcD) ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * (maxD + 1) + 2)) (.int .u16) = some (.int .u16 dlD)) ∧
    (∀ b < 19, Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) = some (.int .u16 0#16)) ∧
    (∀ i < 39, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
    (∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags m stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))

/-- Shape facts of the `bl_tree` / heap / `bl_count` / `depth` region after `build_bl_tree`, from the
`BuildTreePost` of its internal `build_tree(s, &s->bl_desc)`. -/
def BuildBlTreeShape (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  (∃ blmc : BitVec 32, Sem.readVal tags m stBid (Int64.ofNat 2960) (.int .i32) = some (.int .i32 blmc)) ∧
  Sem.readVal tags m stBid (Int64.ofNat 5300) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) ∧
  (∃ hm : Nat, 2 ≤ hm ∧ hm < 573 ∧
    Sem.readVal tags m stBid (Int64.ofNat 5304) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm))) ∧
  (∀ i < 39, ∃ fc dl : BitVec 16,
    Sem.readVal tags m stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m stBid (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
  (∀ b < 16, ∃ bv : BitVec 16,
    Sem.readVal tags m stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) = some (.int .u16 bv)) ∧
  (∀ i < 573, ∃ dv : BitVec 8,
    Sem.readVal tags m stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))

theorem BuildBlTreeShape.congr {tags : TypeEnv} {m m' : Mem} {stBid : BlockId}
    (heq : m'.blocks stBid = m.blocks stBid) (hs : BuildBlTreeShape tags m stBid) :
    BuildBlTreeShape tags m' stBid := by
  have tr : ∀ {ty : CTy} {off : Int64} {v : Val}, Sem.readVal tags m stBid off ty = some v →
      Sem.readVal tags m' stBid off ty = some v := fun h => (readVal_eq_of_blocks_eq tags heq _ _).trans h
  obtain ⟨⟨blmc, s1⟩, s2, ⟨hm, s3a, s3b, s3⟩, s4, s5, s6⟩ := hs
  exact ⟨⟨blmc, tr s1⟩, tr s2, ⟨hm, s3a, s3b, tr s3⟩,
    fun i hi => let ⟨fc, dl, a, b⟩ := s4 i hi; ⟨fc, dl, tr a, tr b⟩,
    fun b hb => let ⟨v, a⟩ := s5 b hb; ⟨v, tr a⟩, fun i hi => let ⟨v, a⟩ := s6 i hi; ⟨v, tr a⟩⟩

def BuildBlTreePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (stBid : BlockId) (maxL maxD maxBlIdx : Nat)
    (lLen dLen blLen : Nat → Nat) (optLen0 staticLen0 : BitVec 64),
    args = [.ptr stBid 0] ∧
    rv = .int .i32 (BitVec.ofInt IntKind.i32.bits maxBlIdx) ∧
    3 ≤ maxBlIdx ∧ maxBlIdx ≤ 18 ∧
    Sem.readVal prog.tags m stBid 2912 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxL)) ∧
    Sem.readVal prog.tags m stBid 2936 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxD)) ∧
    Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0) ∧
    Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
    (∀ i ≤ maxL, lLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i)))) ∧
    (∀ i ≤ maxD, dLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i)))) ∧
    BlkMut m m' stBid (BuildBlTreeModByte maxL maxD) ∧
    Sem.readVal prog.tags m' stBid (Int64.ofNat (212 + 4 * (maxL + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16) ∧
    Sem.readVal prog.tags m' stBid (Int64.ofNat (2504 + 4 * (maxD + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16) ∧
    (∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
    (∀ b < 19, rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags m' stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c))) ∧
    Sem.readVal prog.tags m' stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + BitVec.ofNat 64
        (14 + 3 * (maxBlIdx + 1) + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen))) ∧
    Sem.readVal prog.tags m' stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
    BuildBlTreeShape prog.tags m' stBid ∧
    (256 ≤ maxL ∧ maxL < 286 ∧ maxD < 30) ∧
    -- pure model of the bit-length code lengths (`build_tree(&s->bl_desc)`, `max_length = 7`)
    (∃ f : Nat → Nat, (∀ b < 19, f b = rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b) ∧
      Zlib.Proof.Math.HuffFib.HfLimModel 7 19 f blLen)

def blLoopAnn (prog : Prog) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid : BlockId) (r : Nat) (blLen : Nat → Nat),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.mem = s0.mem ∧ s1.os = s0.os ∧
      2 ≤ r ∧ r ≤ 18 ∧ meas = r - 2 ∧
      s0.regs = [("max_blindex", .undef, .int .i32),
                 ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] ∧
      s1.regs = [("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits r), .int .i32),
                 ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] ∧
      (∀ b < 19, blLen b ≤ 7 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
      (∀ k, r < k → k ≤ 18 → blLen (blOrderNat k) = 0)
  meas := fun s =>
    match s.regs.lookup "max_blindex" with
    | some (.int .i32 bvr, _) => bvr.toInt.toNat - 2
    | _ => 0 }

def buildBlTreeAnn (prog : Prog) : AnnStmt :=
  annotateCStmt { loops := loopAt1 (blLoopAnn prog) }
    treesTU_fn_build_bl_tree.body

theorem buildBlTreeAnn_erase (prog : Prog) :
    (buildBlTreeAnn prog).erase = treesTU_fn_build_bl_tree.body :=
  erase_annotateCStmt _ _

def buildBlTreeStmts (prog : Prog) : List AnnStmt :=
  match buildBlTreeAnn prog with
  | .block ss => ss
  | _ => []

noncomputable def buildBlTreeSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  let fsc := scanTreeSpec h userExt
  let fbt := buildTreeSpec h userExt
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fsc.spec)
    fbt.spec

/-! ## 3. Loop + Return Tail Helper & `buildBlTree_vcFn` -/

private theorem buildBlTree_after_bt_vc
    {prog : Prog} {gEnv : Env} {m0 m m3 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblk sblk3 : Block}
    {maxL maxD : Nat} {lLen dLen blLen : Nat → Nat} {optLen0 staticLen0 : BitVec 64}
    {fnNormal : SymState → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlg : LibGlobalsOk prog gEnv m0 os0 m os)
    (hsb0 : m.blocks stBid = some sblk) (hsrw0 : sblk.perm = .rw)
    (hsb3 : m3.blocks stBid = some sblk3) (hsrw3 : sblk3.perm = .rw)
    (hssz3 : 5968 ≤ sblk3.size) (hsba3 : sblk3.baseAddr.toNat % 8 = 0)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL < 286) (hmaxD2 : maxD < 30) (hl256 : 1 ≤ lLen 256)
    (hmcL_rd : Sem.readVal prog.tags m stBid 2912 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxL)))
    (hmcD_rd : Sem.readVal prog.tags m stBid 2936 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxD)))
    (hopt0 : Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat0 : Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hlLen_rd : ∀ i ≤ maxL, lLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i))))
    (hdLen_rd : ∀ i ≤ maxD, dLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i))))
    (hbm03 : BlkMut m m3 stBid (BuildBlTreeModByte maxL maxD))
    (h65L_3 : Sem.readVal prog.tags m3 stBid (Int64.ofNat (212 + 4 * (maxL + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (h65D_3 : Sem.readVal prog.tags m3 stBid (Int64.ofNat (2504 + 4 * (maxD + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hblLen_3 : ∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags m3 stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b))))
    (hblCode_3 : ∀ b < 19, rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags m3 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c)))
    (hopt_3 : Sem.readVal prog.tags m3 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + BitVec.ofNat 64
        (rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen))))
    (hstat_3 : Sem.readVal prog.tags m3 stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hshape_3 : BuildBlTreeShape prog.tags m3 stBid)
    (hlim_3 : ∃ f : Nat → Nat, (∀ b < 19, f b = rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b) ∧
      Zlib.Proof.Math.HuffFib.HfLimModel 7 19 f blLen) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32)
      { normal := fun s' => fnNormal (s'.exitBlock 1 0)
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' os' => BuildBlTreePost prog gEnv m0 os0 m os [.ptr stBid 0] rv m' os' }
      { regs := [("max_blindex", .undef, .int .i32),
                 ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
        stack := [], mem := m3, os := os }
      ((buildBlTreeStmts prog).drop 4) := by
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_cu8 : sizeofTy prog.tags (.const_ (.typedef "uch" (.int .u8))) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  obtain ⟨b_blo, blk_blo, hblo_lu, hblo_b, hblo_ro, _, hblo_sz, _, _, hblo_rd⟩ := h.bl_order_prop
  have hblo_m : m.blocks b_blo = some blk_blo := TreesCore.libGlobals_ro_block_eq h hlg hblo_b hblo_ro
  have hblo_ne : b_blo ≠ stBid := fun heq => by
    subst heq; rw [hblo_m, Option.some.injEq] at hsb0; subst sblk; rw [hblo_ro] at hsrw0; cases hsrw0
  have hblo_m3 : m3.blocks b_blo = some blk_blo := (hbm03.otherEq b_blo hblo_ne).trans hblo_m
  -- Existence of a nonzero literal length code in `1..15` guarantees `r = 2` is unreachable
  obtain ⟨b_lit, hb_lit1, hb_lit15, hlit_pos⟩ :=
    rleTotalFreq_has_lit_code (fun i hi => (hlLen_rd i hi).1) ⟨256, hmaxL1, hl256⟩
  have hbl_lit_pos : 1 ≤ blLen b_lit :=
    (hblCode_3 b_lit (by omega) (by omega)).1
  obtain ⟨r_lit, hr_lit3, hr_lit19, hr_lit_eq⟩ := blOrderNat_mem_of_lit hb_lit1 hb_lit15
  dsimp only [buildBlTreeStmts, buildBlTreeAnn, loopAt1, treesTU_fn_build_bl_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux,
    List.any, List.contains, List.elem, Bool.or, List.drop]
  rw [vcStmtListGen_cons_mk]
  refine vcStmtGen_forLoop_intro ?hinit ?hstep
  case hinit =>
    dsimp only [↓reduceIte]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits 18)) rfl rfl ⟨_, rfl⟩
      (by
        rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
        exact vcBin_i32_arith (a := 19) (b := 1) (res := 18) (Or.inr (Or.inl ⟨rfl, rfl⟩))
          rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
          ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    dsimp only
    rw [show RegEnv.set [("max_blindex", .undef, .int .i32),
                         ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
        "max_blindex" (.int .i32 (BitVec.ofInt IntKind.i32.bits 18)) (.int .i32) =
      [("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits 18), .int .i32),
       ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] from rfl]
    dsimp only [blLoopAnn]
    rw [show RegEnv.lookup [("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits 18), .int .i32),
                            ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
        "max_blindex" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 18), .int .i32) from rfl]
    dsimp only
    have h18_ti : (BitVec.ofInt IntKind.i32.bits 18).toInt = 18 := rfl
    rw [h18_ti]
    exact ⟨stBid, 18, blLen, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl,
      hblLen_3, fun _ h1 h2 => by omega⟩
  case hstep =>
    rintro meas ⟨r1, stk1, m1, os1⟩ ⟨stBid', r, blLen', hstk1, _, hm1, hos1,
      hr2, hr18, hmeas, hs0_eq, hr1_eq, hblLen', hzero_hi⟩
    dsimp only at hstk1 hm1 hos1 hs0_eq hr1_eq hblLen'
    subst stk1 m1 os1 r1
    injection hs0_eq with _ t1; injection t1 with hs_eq _
    have hst_eq : stBid' = stBid := by injection hs_eq with _ x; injection x with y _; injection y with e _; exact e.symm
    subst stBid'
    have hbl_eq : ∀ b < 19, blLen' b = blLen b := by
      intro b hb
      have heq := (hblLen' b hb).2.symm.trans (hblLen_3 b hb).2
      injection heq with hv; injection hv with _ hbv
      have h1 := congrArg BitVec.toNat hbv
      rw [bv16_tn_ofNat (by have := (hblLen' b hb).1; omega),
        bv16_tn_ofNat (by have := (hblLen_3 b hb).1; omega)] at h1
      exact h1
    dsimp only [↓reduceIte]
    rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := r) (b := 3) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    by_cases hr3 : 3 ≤ r
    · rw [cmpOrd_ge_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      -- Loop body: `if (s->bl_tree[bl_order[max_blindex]].Len != 0) break;`
      obtain ⟨bvo, hblo_r0, hbvo_eq, _⟩ := hblo_rd r (by omega)
      have hblo_r3 : Sem.readVal prog.tags m3 b_blo (Int64.ofNat (0 + 1 * r)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 (blOrderNat r))) := by
        rw [Nat.zero_add, Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hblo_m3.trans hblo_b.symm),
          ← blOrderNat_bv_eq (by omega), ← hbvo_eq]
        exact hblo_r0
      have hbo_lt : blOrderNat r < 19 := blOrderNat_lt_19 (by omega)
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      refine TreesBuild.vcExprR_ctData_read (el := .structTy "ct_data_s") (baseOff := 2748) (idx := blOrderNat r) (foff := 2)
        h.prog_tags_eq rfl hsz_ct hsb3 (by omega) (by omega)
        (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
        (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hsb3 fd_bl_tree rfl (by decide)
          ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcExprR_arr_elem (el := .const_ (.typedef "uch" (.int .u8))) (baseOff := 0) (elemSz := 1) (idx := r)
          rfl hsz_cu8 (by decide) hblo_m3 (by omega) (by omega)
          (vcExprR_gArr rfl rfl hblo_lu ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl,
            by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact bv32_ti_ofNat (by omega)⟩)
          hblo_r3
          ⟨rfl, rfl, rfl, .u8, _, rfl,
            by simp only [show IntKind.u8.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
              IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : blOrderNat r < 2 ^ 8)]⟩)
        (hblLen_3 _ hbo_lt).2 ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_cmp (a := blLen (blOrderNat r)) (b := 0) (Or.inr (Or.inl rfl))
        rfl rfl rfl (u16_valIntNum (by have := (hblLen_3 _ hbo_lt).1; omega))
        (by decide) (by have := (hblLen_3 _ hbo_lt).1; omega) (by decide) ?_
      by_cases hnz : blLen (blOrderNat r) ≠ 0
      · rw [cmpOrd_ne_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        rw [vcStmtGen_breakStmt_mk]
        dsimp only [SymState.exitBlock]
        simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        -- Statement 5: `s->opt_len += 3 * ((ulg)max_blindex + 1) + 5 + 5 + 4;`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
        refine vcD_stField_addSub_u64 (op := .addEq)
          (oldV := optLen0 + BitVec.ofNat 64 (rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen))
          (delta := BitVec.ofNat 64 (14 + 3 * (r + 1)))
          (res := optLen0 + BitVec.ofNat 64
            (14 + 3 * (r + 1) + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen))
          h.prog_tags_eq
          (Or.inl ⟨rfl, by simp only [BitVec.ofNat_add]; bv_omega⟩)
          (by simp [RegEnv.lookup]) hsb3 hsrw3 hssz3 hsba3 fd_opt_len rfl rfl (by decide) (by decide) hopt_3
          ?hrhs_opt (fun m4 hbm34 hopt4 => ?_)
        case hrhs_opt =>
          rw [vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk]
          simp only [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_cast_mk]
          refine vcR_var rfl (by decide) Val.noConfusion ?_
          refine vcCast_int_pure (k2 := .u64) rfl ?_
          rw [vcExprR_lit_mk]
          have hr_v64 : BitVec.ofInt 64 (valIntNum .u64
              (BitVec.ofInt IntKind.u64.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits r)))) =
              BitVec.ofNat 64 r := by
            rw [bv32_valIntNum (by omega) (by omega)]
            simp only [valIntNum, show IntKind.u64.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
              IntKind.bits, BitVec.ofInt_natCast]
            exact (BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)
          have hu64_id : ∀ n : Nat, BitVec.ofInt 64 (valIntNum .u64 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n :=
            fun n => by
              simp only [valIntNum, show IntKind.u64.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
                BitVec.ofInt_natCast]
              exact (BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)
          refine vcBin_u64_arith (v1 := BitVec.ofNat 64 r) (v2 := 1#64) (res := BitVec.ofNat 64 (r + 1))
            (Or.inl ⟨rfl, BitVec.ofNat_add r 1⟩) rfl rfl rfl hr_v64 rfl ?_
          refine vcBin_u64_arith (v1 := 3#64) (v2 := BitVec.ofNat 64 (r + 1))
            (res := BitVec.ofNat 64 (3 * (r + 1)))
            (Or.inr (Or.inr ⟨rfl, BitVec.ofNat_mul 3 (r + 1)⟩)) rfl rfl rfl rfl (hu64_id _) ?_
          rw [vcExprR_lit_mk]
          refine vcBin_u64_arith (v1 := BitVec.ofNat 64 (3 * (r + 1))) (v2 := 5#64)
            (res := BitVec.ofNat 64 (3 * (r + 1) + 5))
            (Or.inl ⟨rfl, BitVec.ofNat_add _ 5⟩) rfl rfl rfl (hu64_id _) rfl ?_
          rw [vcExprR_lit_mk]
          refine vcBin_u64_arith (v1 := BitVec.ofNat 64 (3 * (r + 1) + 5)) (v2 := 5#64)
            (res := BitVec.ofNat 64 (3 * (r + 1) + 10))
            (Or.inl ⟨rfl, by simp only [BitVec.ofNat_add]; bv_omega⟩) rfl rfl rfl (hu64_id _) rfl ?_
          rw [vcExprR_lit_mk]
          refine vcBin_u64_arith (v1 := BitVec.ofNat 64 (3 * (r + 1) + 10)) (v2 := 4#64)
            (res := BitVec.ofNat 64 (14 + 3 * (r + 1)))
            (Or.inl ⟨rfl, by simp only [BitVec.ofNat_add]; bv_omega⟩) rfl rfl rfl (hu64_id _) rfl ?_
          exact ⟨rfl, rfl, rfl, rfl, .u64, _, rfl, rfl, hu64_id _⟩
        -- Statement 6: `return max_blindex;`
        dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
        refine vcR_var rfl (by decide) Val.noConfusion ?_
        dsimp only [CTy.isVoid, Bool.false_eq_true, ↓reduceIte, SymState.exitFn]
        simp only [List.map_nil, freeStack_nil]
        rw [vcCast_int_self]
        have hbm04 : BlkMut m m4 stBid (BuildBlTreeModByte maxL maxD) :=
          (hbm03.trans hbm34).mono (fun off hoff => by
            rcases hoff with h03 | ⟨h1, h2⟩
            · exact h03
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp only at h1; omega,
                by dsimp only at h2; omega⟩)))))
        have hdisj_opt : ∀ off, off + 2 ≤ 5912 ∨ 5920 ≤ off →
            ∀ j < sizeofTy prog.tags (.int .u16), ¬ (5912 ≤ off + j ∧ off + j < 5912 + 8) := by
          intro off hor j hj
          rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj ⊢
          intro ⟨_, _⟩; omega
        exact ⟨rfl, blkMut_libGlobalsOk_of_rw hsb0 hsrw0 hlg hbm04,
          stBid, maxL, maxD, r, lLen, dLen, blLen, optLen0, staticLen0,
          rfl, rfl, hr3, hr18, hmcL_rd, hmcD_rd, hopt0, hstat0, hlLen_rd, hdLen_rd, hbm04,
          (hbm34.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb3 (by omega)
            (hdisj_opt (212 + 4 * (maxL + 1) + 2) (Or.inl (by omega)))).trans h65L_3,
          (hbm34.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb3 (by omega)
            (hdisj_opt (2504 + 4 * (maxD + 1) + 2) (Or.inl (by omega)))).trans h65D_3,
          fun b hb => ⟨(hblLen_3 b hb).1,
            (hbm34.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb3 (by omega)
              (hdisj_opt (2748 + 4 * b + 2) (Or.inl (by omega)))).trans (hblLen_3 b hb).2⟩,
          fun b hb hfb => let ⟨hpos, c, hc, hrd⟩ := hblCode_3 b hb hfb
            ⟨hpos, c, hc, (hbm34.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb3 (by omega)
              (hdisj_opt (2748 + 4 * b) (Or.inl (by omega)))).trans hrd⟩,
          hopt4,
          (hbm34.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u64) hsb3 (by decide) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj ⟨_, _⟩; omega)).trans hstat_3,
          by
            have tr : ∀ {ty : CTy} (off : Nat) {v : Val}, off + sizeofTy prog.tags ty ≤ 5912 →
                Sem.readVal prog.tags m3 stBid (Int64.ofNat off) ty = some v →
                Sem.readVal prog.tags m4 stBid (Int64.ofNat off) ty = some v :=
              fun {_} off {_} hle hrd => (hbm34.readVal_nat_unchanged (tags := prog.tags) hsb3 (by omega)
                (fun j hj hP => by dsimp only at hP; omega)).trans hrd
            obtain ⟨⟨blmc, s1⟩, s2, ⟨hm, s3a, s3b, s3⟩, s4, s5, s6⟩ := hshape_3
            refine ⟨⟨blmc, tr 2960 (by rw [sizeofTy_int]; decide) s1⟩, tr 5300 (by rw [sizeofTy_int]; decide) s2,
              ⟨hm, s3a, s3b, tr 5304 (by rw [sizeofTy_int]; decide) s3⟩, fun i hi => ?_, fun b hb => ?_,
              fun i hi => ?_⟩
            · obtain ⟨fc, dl, a, b⟩ := s4 i hi
              exact ⟨fc, dl, tr _ (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; omega) a,
                tr _ (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; omega) b⟩
            · obtain ⟨v, a⟩ := s5 b hb
              exact ⟨v, tr _ (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; omega) a⟩
            · obtain ⟨v, a⟩ := s6 i hi
              exact ⟨v, tr _ (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; omega) a⟩,
          ⟨hmaxL1, hmaxL2, hmaxD2⟩, hlim_3⟩
      · have hbl_z : blLen (blOrderNat r) = 0 := Classical.not_not.mp hnz
        rw [cmpOrd_ne_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        dsimp only [SymState.exitBlock]
        simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        -- Step `max_blindex--`
        refine vcD_var_incDec_i32 (op := .postDec) (a := r) (a' := ((r - 1 : Nat) : Int))
          rfl (by dsimp only; omega) (by omega) (by omega) ?_
        dsimp only
        rw [show RegEnv.set [("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits r), .int .i32),
                             ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
            "max_blindex" (.int .i32 (BitVec.ofInt IntKind.i32.bits ((r - 1 : Nat) : Int))) (.int .i32) =
          [("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits ((r - 1 : Nat) : Int)), .int .i32),
           ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] from rfl]
        dsimp only [blLoopAnn]
        rw [show RegEnv.lookup [("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits ((r - 1 : Nat) : Int)), .int .i32),
                                ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
            "max_blindex" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits ((r - 1 : Nat) : Int)), .int .i32) from rfl]
        dsimp only
        rw [bv32_ti_ofNat (by omega : r - 1 < 2 ^ 31), Int.toNat_natCast]
        refine ⟨by omega, stBid, r - 1, blLen, rfl, rfl, rfl, rfl, by omega, by omega, rfl, rfl, rfl,
          hblLen_3, fun k hk1 hk2 => ?_⟩
        by_cases hkr : k = r
        · subst hkr; exact hbl_z
        · rw [← hbl_eq (blOrderNat k) (blOrderNat_lt_19 (by omega))]
          exact hzero_hi k (by omega) hk2
    · -- Loop exit via `max_blindex < 3` (`r = 2`) is impossible because `r_lit ∈ [3, 18]` has `blLen ≥ 1`
      exfalso
      have hr_eq2 : r = 2 := by omega
      have hz := hzero_hi r_lit (by omega) (by omega)
      rw [hbl_eq (blOrderNat r_lit) (blOrderNat_lt_19 hr_lit19), hr_lit_eq] at hz
      omega

theorem buildBlTree_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (buildBlTreeSpecEnv h userExt)
      treesTU_fn_build_bl_tree (buildBlTreeAnn prog)
      (BuildBlTreePre prog gEnv m0 os0) (BuildBlTreePost prog gEnv m0 os0) := by
  let fsc := scanTreeSpec h userExt
  let fbt := buildTreeSpec h userExt
  have hctr_bt : (buildBlTreeSpecEnv h userExt).toContracts "build_tree" = some fbt.spec.toCallContract := by
    dsimp only [buildBlTreeSpecEnv]
    rw [SpecEnv.toContracts_apply, ← show fbt.spec.sym = "build_tree" from fbt.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_sc : (buildBlTreeSpecEnv h userExt).toContracts "scan_tree" = some fsc.spec.toCallContract := by
    dsimp only [buildBlTreeSpecEnv]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [fbt.sym_eq]; decide),
      ← show fsc.spec.sym = "scan_tree" from fsc.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlg, stBid, sblk, maxL, maxD, lLen, dLen, optLen0, staticLen0,
    rfl, hsb, hsrw, hssz, hsba, htd_bl, hmaxL1, hmaxL2, hmaxD1, hmaxD2, hl256,
    hmcL_rd, hmcD_rd, hopt0, hstat0, hlLen_rd, hfcdlL, hdLen_rd, hfcdlD, hbl0_z, hfcdlBl, hdep0⟩
  have htail := @buildBlTree_after_bt_vc prog gEnv m0 m
  dsimp only [treesTU_fn_build_bl_tree, buildBlTreeAnn, loopAt1, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk]
  dsimp only [vcDeclList]
  refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ?_⟩
  -- 1. `scan_tree(s, (ct_data *)s->dyn_ltree, s->l_desc.max_code);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_scan_tree ?_
  dsimp only [CTy.unqual]; rw [hctr_sc]; dsimp only [CallSpec.toCallContract]
  refine ⟨fsc.sym_eq.symm, fsc.retTy_eq.symm, by rw [fsc.paramTys_eq], fsc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_cast_stTree h.prog_tags_eq (by simp [RegEnv.lookup]) hsb fd_dyn_ltree rfl (by decide) ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_stDesc_maxCode h.prog_tags_eq (by simp [RegEnv.lookup]) hsb fd_l_desc rfl (by decide) hmcL_rd ?_
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco1 : Sem.coerceCallArgs m fsc.spec.paramTys fsc.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
       (.ptr stBid (Int64.ofNat 212), .ptr ctDataCTy),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits maxL), .int .i32)] =
      some [.ptr stBid 0, .ptr stBid (Int64.ofNat 212), .int .i32 (BitVec.ofInt IntKind.i32.bits maxL)] := by
    rw [fsc.paramTys_eq, fsc.variadic_eq]
    dsimp only [treesTU_fn_scan_tree, Sem.coerceCallArgs, List.map, List.length,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, guard_true, List.zip, List.zipWith,
      List.mapM, List.mapM.loop, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.valAsInt?, Sem.ofIntCast, show IntKind.i32.signed = true from rfl,
      bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux]
    rw [bv32_ti_ofNat (by omega : maxL < 2 ^ 31)]; rfl
  rw [hco1]; dsimp only; rw [fsc.pre_eq]
  refine ⟨⟨stBid, sblk, 212, maxL, lLen, fun _ => 0, rfl, hsb, hsrw, hssz, hsba,
    by decide, by omega, by omega, by omega, hlLen_rd, hfcdlL,
    fun b hb => ⟨Nat.zero_le 600, hbl0_z b hb⟩⟩, ?_⟩
  rintro _ m1 os1 hpost1
  rw [fsc.post_eq] at hpost1
  rcases hpost1 with ⟨rfl, rfl, stBid1, to1, mc1, lLen1, blFreq0_1, harg1, _, _, hlLen1, hbl0_1,
    hbm01, h65L_1, hbl_m1⟩
  injection harg1 with hp1 t1; injection hp1 with hst1 _; subst stBid1
  injection t1 with hp2 t2; injection hp2 with _ hto1
  have eto1 : to1 = 212 := by
    have := congrArg Int64.toInt hto1
    rw [@int64_ofNat_toInt to1 (by omega), @int64_ofNat_toInt 212 (by decide)] at this; omega
  subst to1
  injection t2 with hp3 _; injection hp3 with _ hmc1
  have emc1 : mc1 = maxL := by
    have := congrArg BitVec.toInt hmc1
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at this; omega
  subst mc1
  have hlLen1_eq : ∀ i ≤ maxL, lLen1 i = lLen i := by
    intro i hi
    have heq := (hlLen1 i hi).2.symm.trans (hlLen_rd i hi).2
    injection heq with hv; injection hv with _ hbv
    have h1 := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (by have := (hlLen1 i hi).1; omega), bv16_tn_ofNat (by have := (hlLen_rd i hi).1; omega)] at h1
    exact h1
  have hrleL_eq : ∀ b, rleTotalFreq lLen1 maxL b = rleTotalFreq lLen maxL b :=
    fun b => (rleRun_congr (fun i hi => hlLen1_eq i hi) (maxL + 1) (Nat.le_refl _)).2 b
  have hbl0_1_eq : ∀ b < 19, blFreq0_1 b = 0 := by
    intro b hb
    have heq := (hbl0_1 b hb).2.symm.trans (hbl0_z b hb)
    injection heq with hv; injection hv with _ hbv
    have h1 := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (by have := (hbl0_1 b hb).1; omega)] at h1; exact h1
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm01.blkRel sblk hsb
  have hsrw1 : sblk1.perm = .rw := hmeta1.2.2.1.trans hsrw
  have hssz1 : 5968 ≤ sblk1.size := by rw [hmeta1.1]; exact hssz
  have hsba1 : sblk1.baseAddr.toNat % 8 = 0 := by rw [hmeta1.2.2.2.2]; exact hsba
  have hmcD_m1 : Sem.readVal prog.tags m1 stBid 2936 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxD)) :=
    (hbm01.readVal_nat_unchanged (tags := prog.tags) (ty := .int .i32) hsb (by decide) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, ScanTreeModByte]
      intro j hj hmod; rcases hmod with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)).trans hmcD_rd
  -- 2. `scan_tree(s, (ct_data *)s->dyn_dtree, s->d_desc.max_code);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_scan_tree ?_
  dsimp only [CTy.unqual]; rw [hctr_sc]; dsimp only [CallSpec.toCallContract]
  refine ⟨fsc.sym_eq.symm, fsc.retTy_eq.symm, by rw [fsc.paramTys_eq], fsc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_cast_stTree h.prog_tags_eq (by simp [RegEnv.lookup]) hsb1 fd_dyn_dtree rfl (by decide) ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_stDesc_maxCode h.prog_tags_eq (by simp [RegEnv.lookup]) hsb1 fd_d_desc rfl (by decide) hmcD_m1 ?_
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco2 : Sem.coerceCallArgs m1 fsc.spec.paramTys fsc.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
       (.ptr stBid (Int64.ofNat 2504), .ptr ctDataCTy),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits maxD), .int .i32)] =
      some [.ptr stBid 0, .ptr stBid (Int64.ofNat 2504), .int .i32 (BitVec.ofInt IntKind.i32.bits maxD)] := by
    rw [fsc.paramTys_eq, fsc.variadic_eq]
    dsimp only [treesTU_fn_scan_tree, Sem.coerceCallArgs, List.map, List.length,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, guard_true, List.zip, List.zipWith,
      List.mapM, List.mapM.loop, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.valAsInt?, Sem.ofIntCast, show IntKind.i32.signed = true from rfl,
      bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux]
    rw [bv32_ti_ofNat (by omega : maxD < 2 ^ 31)]; rfl
  rw [hco2]; dsimp only; rw [fsc.pre_eq]
  have hrleL_le : ∀ b < 19, rleTotalFreq lLen maxL b ≤ 600 := by
    intro b hb
    have hsum := rleTotalFreq_sum_le (fun i hi => (hlLen_rd i hi).1)
    have hle := le_rs (F := rleTotalFreq lLen maxL) hb; omega
  have hdisj_d : ∀ off, 2504 ≤ off → off + 2 ≤ 2748 →
      ∀ j < sizeofTy prog.tags (.int .u16), ¬ ScanTreeModByte 212 maxL (off + j) := by
    intro off hlo hhi j hj
    rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits, ScanTreeModByte] at hj ⊢
    rintro (⟨_, _⟩ | ⟨_, _, _⟩) <;> omega
  refine ⟨⟨stBid, sblk1, 2504, maxD, dLen, rleTotalFreq lLen maxL,
    rfl, hsb1, hsrw1, hssz1, hsba1, by decide, hmaxD1, by omega, by omega,
    fun i hi => ⟨(hdLen_rd i hi).1,
      (hbm01.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega)
        (hdisj_d _ (by omega) (by omega))).trans (hdLen_rd i hi).2⟩,
    let ⟨fcD, dlD, h1, h2⟩ := hfcdlD
    ⟨fcD, dlD,
      (hbm01.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega)
        (hdisj_d _ (by omega) (by omega))).trans h1,
      (hbm01.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega)
        (hdisj_d _ (by omega) (by omega))).trans h2⟩,
    fun b hb => ⟨hrleL_le b hb, by
      have := hbl_m1 b hb
      rw [hbl0_1_eq b hb, Nat.zero_add, hrleL_eq b] at this; exact this⟩⟩, ?_⟩
  rintro _ m2 os2 hpost2
  rw [fsc.post_eq] at hpost2
  rcases hpost2 with ⟨rfl, rfl, stBid2, to2, mc2, dLen2, blFreq0_2, harg2, _, _, hdLen2, hbl0_2,
    hbm12, h65D_2, hbl_m2⟩
  injection harg2 with hp1 t1; injection hp1 with hst2 _; subst stBid2
  injection t1 with hp2 t2; injection hp2 with _ hto2
  have eto2 : to2 = 2504 := by
    have := congrArg Int64.toInt hto2
    rw [@int64_ofNat_toInt to2 (by omega), @int64_ofNat_toInt 2504 (by decide)] at this; omega
  subst to2
  injection t2 with hp3 _; injection hp3 with _ hmc2
  have emc2 : mc2 = maxD := by
    have := congrArg BitVec.toInt hmc2
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at this; omega
  subst mc2
  have hdLen2_eq : ∀ i ≤ maxD, dLen2 i = dLen i := by
    intro i hi
    have h_m1 := ((hbm01.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega)
      (hdisj_d _ (by omega) (by omega))).trans (hdLen_rd i hi).2)
    have heq := (hdLen2 i hi).2.symm.trans h_m1
    injection heq with hv; injection hv with _ hbv
    have h1 := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (by have := (hdLen2 i hi).1; omega), bv16_tn_ofNat (by have := (hdLen_rd i hi).1; omega)] at h1
    exact h1
  have hrleD_eq : ∀ b, rleTotalFreq dLen2 maxD b = rleTotalFreq dLen maxD b :=
    fun b => (rleRun_congr (fun i hi => hdLen2_eq i hi) (maxD + 1) (Nat.le_refl _)).2 b
  have hbl0_2_eq : ∀ b < 19, blFreq0_2 b = rleTotalFreq lLen maxL b := by
    intro b hb
    have h_m1 := hbl_m1 b hb
    rw [hbl0_1_eq b hb, Nat.zero_add, hrleL_eq b] at h_m1
    have heq := (hbl0_2 b hb).2.symm.trans h_m1
    injection heq with hv; injection hv with _ hbv
    have h1 := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (by have := (hbl0_2 b hb).1; omega), bv16_tn_ofNat (by have := hrleL_le b hb; omega)] at h1
    exact h1
  have hbm02 := hbm01.trans hbm12
  obtain ⟨sblk2, hsb2, hmeta2, _⟩ := hbm02.blkRel sblk hsb
  have hsrw2 : sblk2.perm = .rw := hmeta2.2.2.1.trans hsrw
  have hssz2 : 5968 ≤ sblk2.size := by rw [hmeta2.1]; exact hssz
  have hsba2 : sblk2.baseAddr.toNat % 8 = 0 := by rw [hmeta2.2.2.2.2]; exact hsba
  -- 3. `build_tree(s, (tree_desc *)(&(s->bl_desc)));`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_build_tree ?_
  dsimp only [CTy.unqual]; rw [hctr_bt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbt.sym_eq.symm, fbt.retTy_eq.symm, by rw [fbt.paramTys_eq], fbt.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk]
  simp only [vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_addrOf_mk, vcExprL_paren_mk]
  refine vcExprL_stDesc (sVar := "s") h.prog_tags_eq rfl fd_bl_desc (vcCast_ptr_self ?_)
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, List.cons_append, CTy.decay, fd_bl_desc]
  have hco3 : Sem.coerceCallArgs m2 fbt.spec.paramTys fbt.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
       (.ptr stBid (Int64.ofNat 2952), .ptr (.typedef "tree_desc" (.structTy "tree_desc_s")))] =
      some [.ptr stBid 0, .ptr stBid (Int64.ofNat 2952)] := by
    rw [fbt.paramTys_eq, fbt.variadic_eq]; rfl
  rw [hco3]; dsimp only; rw [fbt.pre_eq]
  have hdisj_hi : ∀ {ty : CTy} (off : Nat), sizeofTy prog.tags ty ≤ 8 → 2824 ≤ off →
      ∀ j < sizeofTy prog.tags ty, ¬ (ScanTreeModByte 212 maxL (off + j) ∨ ScanTreeModByte 2504 maxD (off + j)) := by
    intro ty off hsz hge j hj
    dsimp only [ScanTreeModByte]
    rintro ((⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, _⟩ | ⟨_, _, _⟩)) <;> omega
  have hbl_m2_freq : ∀ i < 19,
      rleTotalFreq lLen maxL i + rleTotalFreq dLen maxD i < 65536 ∧
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (rleTotalFreq lLen maxL i + rleTotalFreq dLen maxD i))) := by
    intro i hi
    have hsumD := rleTotalFreq_sum_le (fun k hk => (hdLen_rd k hk).1)
    have hleD := le_rs (F := rleTotalFreq dLen maxD) hi
    have hleL := hrleL_le i hi
    have hm := hbl_m2 i hi
    rw [hbl0_2_eq i hi, hrleD_eq i] at hm
    exact ⟨by omega, hm⟩
  have htd_m2 : TreeDescMemOk prog m2 stBid .bl :=
    TreeDescMemOk.congr_stBlk hbm02.otherEq
      (fun blk hb => by rw [hsb, Option.some.injEq] at hb; subst hb; exact hsrw)
      (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .ptr ctDataCTy) hsb (by decide)
        (hdisj_hi 2952 (by rw [sizeofTy_ptr]; decide) (by decide)))
      (hbm02.readVal_nat_unchanged (tags := prog.tags)
        (ty := .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) hsb (by decide)
        (hdisj_hi 2968 (by rw [sizeofTy_ptr]; decide) (by decide)))
      htd_bl
  refine ⟨⟨stBid, sblk2, .bl, fun i => rleTotalFreq lLen maxL i + rleTotalFreq dLen maxD i,
    optLen0, staticLen0, rfl, hsb2, hsrw2, hssz2, hsba2, htd_m2,
    (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u64) hsb (by decide)
      (hdisj_hi 5912 (by rw [sizeofTy_int]; decide) (by decide))).trans hopt0,
    (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u64) hsb (by decide)
      (hdisj_hi 5920 (by rw [sizeofTy_int]; decide) (by decide))).trans hstat0,
    hbl_m2_freq,
    fun i hi => by
      dsimp only [TreeKind.treeCap, TreeKind.elems, TreeKind.treeOff] at hi ⊢
      by_cases hi19 : i < 19
      · obtain ⟨_, dl0, _, hdl0⟩ := hfcdlBl i hi
        exact ⟨_, dl0, (hbl_m2_freq i hi19).2,
          (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, ScanTreeModByte]
            intro j hj hmod
            rcases hmod with (⟨_, _⟩ | ⟨_, _, hrem⟩) | (⟨_, _⟩ | ⟨_, _, hrem⟩) <;> omega)).trans hdl0⟩
      · obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hfcdlBl i hi
        exact ⟨fc0, dl0,
          (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega)
            (hdisj_hi (2748 + 4 * i) (by rw [sizeofTy_int]; decide) (by omega))).trans hfc0,
          (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega)
            (hdisj_hi (2748 + 4 * i + 2) (by rw [sizeofTy_int]; decide) (by omega))).trans hdl0⟩,
    fun i hi => let ⟨dv, hdv⟩ := hdep0 i hi
      ⟨dv, (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u8) hsb (by omega)
        (hdisj_hi (5308 + i) (by rw [sizeofTy_int]; decide) (by omega))).trans hdv⟩⟩, ?_⟩
  rintro _ m3 os3 hpost3
  rw [fbt.post_eq] at hpost3
  rcases hpost3 with ⟨rfl, rfl, stBid3, tk3, mcBl, hmBl, freqBl, blLen, optLen2, staticLen2,
    harg3, hopt2_rd, hstat2_rd, hfreqBl_rd, hbm23, hmcBl1, hmcBl_lt, hhm1, hhm2,
    hmcBl_rd, hhl_rd, hhm_rd, hblLen_3, hhi_z, hpos_len, hcode_rd, hent_rd, hcnt_rd, hdep_rd, hopt_3, hstat_3, _, _, _, _, hlimBl⟩
  injection harg3 with hp1 t1; injection hp1 with hst3 _; subst stBid3
  injection t1 with hp2 _; injection hp2 with _ htk3
  have etk3 : tk3 = .bl := TreeKind.descOff_inj (by
    have := congrArg Int64.toInt htk3
    rw [@int64_ofNat_toInt tk3.descOff (by have := tk3.bounds; omega), @int64_ofNat_toInt 2952 (by decide)] at this
    dsimp only [TreeKind.descOff] at this ⊢; omega)
  subst tk3
  have hopt2_eq : optLen2 = optLen0 := by
    have hm2_opt := (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u64) hsb (by decide)
      (hdisj_hi 5912 (by rw [sizeofTy_int]; decide) (by decide))).trans hopt0
    have heq := hopt2_rd.symm.trans hm2_opt; cases heq; rfl
  subst optLen2
  have hstat2_eq : staticLen2 = staticLen0 := by
    have hm2_stat := (hbm02.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u64) hsb (by decide)
      (hdisj_hi 5920 (by rw [sizeofTy_int]; decide) (by decide))).trans hstat0
    have heq := hstat2_rd.symm.trans hm2_stat; cases heq; rfl
  subst staticLen2
  have hfreqBl_eq : ∀ b < 19, freqBl b = rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b := by
    intro b hb
    have heq := (hfreqBl_rd b hb).2.symm.trans (hbl_m2_freq b hb).2
    injection heq with hv; injection hv with _ hbv
    have h1 := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (hfreqBl_rd b hb).1, bv16_tn_ofNat (hbl_m2_freq b hb).1] at h1
    exact h1
  have hbm03 : BlkMut m m3 stBid (BuildBlTreeModByte maxL maxD) :=
    (hbm02.trans hbm23).mono (fun off hoff => by
      rcases hoff with (h1 | h2) | h3
      · rcases h1 with ⟨a, b⟩ | ⟨a, b, _⟩
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr (Or.inr (Or.inl ⟨a, by dsimp [TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems]; omega⟩))
      · rcases h2 with ⟨a, b⟩ | ⟨a, b, _⟩
        · exact Or.inr (Or.inl ⟨a, b⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, by dsimp [TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems]; omega⟩))
      · exact Or.inr (Or.inr h3))
  obtain ⟨sblk3, hsb3, hmeta3, _⟩ := hbm03.blkRel sblk hsb
  have h65L_m2 : Sem.readVal prog.tags m2 stBid (Int64.ofNat (212 + 4 * (maxL + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16) :=
    (hbm12.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb1 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, ScanTreeModByte]
      intro j hj hmod; rcases hmod with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)).trans h65L_1
  have h65L_3 : Sem.readVal prog.tags m3 stBid (Int64.ofNat (212 + 4 * (maxL + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16) :=
    (hbm23.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb2 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, BuildTreeModByte,
        TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
      intro j hj hmod; rcases hmod with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans h65L_m2
  have h65D_3 : Sem.readVal prog.tags m3 stBid (Int64.ofNat (2504 + 4 * (maxD + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16) :=
    (hbm23.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb2 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, BuildTreeModByte,
        TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
      intro j hj hmod; rcases hmod with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans h65D_2
  have hopt_sum_eq : rs64 (fun b =>
      BitVec.ofNat 64 (freqBl b) * BitVec.ofNat 64 (blLen b + TreeKind.bl.extraFn b)) 19 =
      BitVec.ofNat 64 (rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) := by
    have h1 : rs64 (fun b => BitVec.ofNat 64 (freqBl b) * BitVec.ofNat 64 (blLen b + TreeKind.bl.extraFn b)) 19 =
        rs64 (fun b => BitVec.ofNat 64 ((rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b) *
          (blLen b + extraBlbitsNat b))) 19 :=
      rs64_congr (fun b hb => by rw [hfreqBl_eq b hb]; dsimp only [TreeKind.extraFn]; exact (BitVec.ofNat_mul _ _).symm)
    rw [h1, rs64_ofNat_eq,
      rleTotalBits_eq_opt (fun i hi => (hlLen_rd i hi).1),
      rleTotalBits_eq_opt (fun i hi => (hdLen_rd i hi).1), ← rs_add]
    exact congrArg (BitVec.ofNat 64) (rs_congr (fun _ _ => Nat.right_distrib _ _ _))
  dsimp only [TreeKind.elems, TreeKind.maxLen, TreeKind.treeOff, TreeKind.hasStatic] at hblLen_3 hpos_len hhi_z hopt_3 hstat_3
  rw [hopt_sum_eq] at hopt_3
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at hstat_3
  have hres := htail
    (contracts := (buildBlTreeSpecEnv h userExt).toContracts)
    (fnNormal := fun s' => BuildBlTreePost prog gEnv m0 os0 m os3 [.ptr stBid 0] .undef s'.exitFn s'.os)
    h hlg hsb hsrw hsb3 (hmeta3.2.2.1.trans hsrw)
    (by rw [hmeta3.1]; exact hssz) (by rw [hmeta3.2.2.2.2]; exact hsba)
    hmaxL1 hmaxL2 hmaxD2 hl256 hmcL_rd hmcD_rd hopt0 hstat0 hlLen_rd hdLen_rd hbm03 h65L_3 h65D_3 hblLen_3
    (fun b hb hnz => by
      rw [← hfreqBl_eq b hb] at hnz
      have hpos := hpos_len b hb hnz
      have hle_mc : b ≤ mcBl := by
        apply Classical.byContradiction; intro hgt
        exact hnz (hhi_z b (by omega) hb).1
      exact ⟨hpos, hcode_rd b hle_mc (by omega)⟩)
    hopt_3 hstat_3 ⟨⟨_, hmcBl_rd⟩, hhl_rd, ⟨hmBl, hhm1, hhm2, hhm_rd⟩, hent_rd, hcnt_rd, hdep_rd⟩
    ⟨freqBl, hfreqBl_eq, hlimBl (by
      have h1 := rleTotalFreq_sum_le (fun i hi => (hlLen_rd i hi).1)
      have h2 := rleTotalFreq_sum_le (fun i hi => (hdLen_rd i hi).1)
      have e : rs freqBl 19 = rs (rleTotalFreq lLen maxL) 19 + rs (rleTotalFreq dLen maxD) 19 := by
        rw [← rs_add]; exact rs_congr hfreqBl_eq
      show rs freqBl 19 < 65536
      omega)⟩
  dsimp only [buildBlTreeStmts, buildBlTreeAnn, loopAt1, treesTU_fn_build_bl_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.any, List.contains, List.elem, Bool.or, List.drop] at hres
  exact hres

noncomputable def buildBlTreeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_build_bl_tree (BuildBlTreePre prog gEnv m0 os0) (BuildBlTreePost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (buildBlTreeSpecEnv h userExt)
    treesTU_fn_build_bl_tree (buildBlTreeAnn prog)
    (BuildBlTreePre prog gEnv m0 os0) (BuildBlTreePost prog gEnv m0 os0)
    h.prog_fns_build_bl_tree (buildBlTreeAnn_erase prog)
    (fun p hp => by simp [treesTU_fn_build_bl_tree] at hp; subst hp; rfl)
    (Or.inl rfl)
    ?heff ?hext ?hpre ?hdrop (buildBlTree_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨_, stBid, sblk, _, _, _, _, _, _, rfl, hsb, _⟩
      ⟨rfl, _, stBid', _, _, _, _, _, _, _, _, harg, _, _, _, _, _, _, _, _, _, hbm, _⟩
    injection harg with h1 _; injection h1 with hst _; subst stBid'
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    exact ⟨[], fun b => b = stBid, fun _ => False, fun _ => False,
      hbm.to_localEffect ((hslot.agree stBid hnot).trans hsb),
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => hnot (h ▸ hx)⟩⟩
  case hext =>
    rintro m1 m1' m2' os1 os2 args rv hnb hblks
      ⟨rfl, hlg', stBid, maxL, maxD, maxBlIdx, lLen, dLen, blLen, optLen0, staticLen0,
       rfl, rfl, hr3, hr18, hmcL, hmcD, hopt0, hstat0, hlLen, hdLen,
       hbm, h65L, h65D, hblLen, hblCode, hopt', hstat', hsh, hmx⟩
    have hag := hblks stBid
    exact ⟨rfl, LibGlobalsOk.congr_blocks hblks hlg',
      stBid, maxL, maxD, maxBlIdx, lLen, dLen, blLen, optLen0, staticLen0,
      rfl, rfl, hr3, hr18, hmcL, hmcD, hopt0, hstat0, hlLen, hdLen,
      ⟨Nat.le_trans hbm.nextLe hnb, fun b hne => (hblks b).trans (hbm.otherEq b hne),
       fun s0 hs0 => by
         obtain ⟨s1, hs1, hmeta, hbytes⟩ := hbm.blkRel s0 hs0
         exact ⟨s1, hag.trans hs1, hmeta, hbytes⟩⟩,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans h65L,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans h65D,
      fun b hb => ⟨(hblLen b hb).1, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans (hblLen b hb).2⟩,
      fun b hb hfb => let ⟨hp, c, hc, hrd⟩ := hblCode b hb hfb
        ⟨hp, c, hc, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hrd⟩,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hopt',
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hstat', BuildBlTreeShape.congr hag hsh, hmx⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlg, stBid, sblk, maxL, maxD, lLen, dLen, optLen0, staticLen0,
       rfl, hsb, hsrw, hssz, hsba, htd, hmaxL1, hmaxL2, hmaxD1, hmaxD2, hl256,
       hmcL, hmcD, hopt0, hstat0, hlLen, ⟨fcL, dlL, hfcL, hdlL⟩,
       hdLen, ⟨fcD, dlD, hfcD, hdlD⟩, hbl0, hfcdlBl, hdep0⟩
    have hs_eq := hslot.agree stBid (hslot.not_mem_of_some hsb)
    rcases htd with ⟨sdBid, ebBid, sdblk, ebblk, stOpt, r0, r16, hsd_b, hsd_ro, hsd_sz,
      heb_b, heb_ro, heb_sz, r_eb, r_base, r_el, r_ml, heb_rd, hst_sp⟩
    have hsd_eq := hslot.agree sdBid (hslot.not_mem_of_some hsd_b)
    have heb_eq := hslot.agree ebBid (hslot.not_mem_of_some heb_b)
    refine ⟨hslot.libGlobalsOk hlg, stBid, sblk, maxL, maxD, lLen, dLen, optLen0, staticLen0,
      rfl, hs_eq.trans hsb, hsrw, hssz, hsba,
      ⟨sdBid, ebBid, sdblk, ebblk, stOpt,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans r0,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans r16,
        hsd_eq.trans hsd_b, hsd_ro, hsd_sz, heb_eq.trans heb_b, heb_ro, heb_sz,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_eb,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_base,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_el,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_ml,
        fun j hj => (readVal_eq_of_blocks_eq prog.tags heb_eq _ _).trans (heb_rd j hj), ?_⟩,
      hmaxL1, hmaxL2, hmaxD1, hmaxD2, hl256,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hmcL,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hmcD,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hopt0,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hstat0,
      fun i hi => ⟨(hlLen i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hlLen i hi).2⟩,
      ⟨fcL, dlL, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hfcL,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hdlL⟩,
      fun i hi => ⟨(hdLen i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hdLen i hi).2⟩,
      ⟨fcD, dlD, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hfcD,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hdlD⟩,
      fun b hb => (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hbl0 b hb),
      fun i hi => let ⟨fc, dl, h1, h2⟩ := hfcdlBl i hi
        ⟨fc, dl, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans h1,
          (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans h2⟩,
      fun i hi => let ⟨dv, h1⟩ := hdep0 i hi; ⟨dv, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans h1⟩⟩
    cases stOpt with
    | none => exact (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans hst_sp
    | some _ => cases hst_sp
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨hlg_c, stBid, sblk, _, _, _, _, _, _, rfl, hsb, _⟩
      ⟨rfl, hlg_a, stBid', maxL, maxD, maxBlIdx, lLen, dLen, blLen, optLen0, staticLen0,
       harg, rfl, hr3, hr18, hmcL, hmcD, hopt0, hstat0, hlLen, hdLen,
       hbm, h65L, h65D, hblLen, hblCode, hopt', hstat', hsh, hmx⟩
    have harg' := harg
    injection harg' with h1 _; injection h1 with hst _; subst stBid'
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    have hs_in := hslot.agree stBid hnot
    have hs_drop := dropBlks_blocks_not_mem m_after bs hnot
    exact ⟨rfl, hslot.drop_libGlobalsOk hlg_c hlg_a,
      stBid, maxL, maxD, maxBlIdx, lLen, dLen, blLen, optLen0, staticLen0,
      harg, rfl, hr3, hr18,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hmcL,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hmcD,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hopt0,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hstat0,
      fun i hi => ⟨(hlLen i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hlLen i hi).2⟩,
      fun i hi => ⟨(hdLen i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hdLen i hi).2⟩,
      hbm.dropBlks_step hslot hnot,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans h65L,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans h65D,
      fun b hb => ⟨(hblLen b hb).1, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans (hblLen b hb).2⟩,
      fun b hb hfb => let ⟨hp, c, hc, hrd⟩ := hblCode b hb hfb
        ⟨hp, c, hc, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hrd⟩,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hopt',
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hstat', BuildBlTreeShape.congr hs_drop hsh, hmx⟩

end Zlib.Proof.TreesBlTree
