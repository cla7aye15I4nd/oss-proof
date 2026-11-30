import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build

/-!
# Unified Tree Descriptor (`TreeKind`) & `gen_bitlen` Setup (`Zlib.Proof.TreesBitlenSetup`)

Provides `TreeKind`, `TreeDescMemOk`, pure `gen_bitlen` / Kraft-repair combinators,
register-state encoding, and loop invariant annotations (`genBitlenAnn`) for `gen_bitlen`.
-/

namespace Zlib.Proof.TreesBitlenSetup

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 4096

/-! ## 1. Unified Tree Descriptor (`TreeKind`) & Pure `gen_bitlen` Helpers -/

/-- Exact `extra_lbits` lookup as `Nat`. -/
def extraLbitsNat (i : Nat) : Nat :=
  if i < 257 then 0 else (Zlib.Trees.treesTU_vals_extra_lbits[i - 257]!).toNat

/-- Exact `extra_dbits` lookup as `Nat`. -/
def extraDbitsNat (i : Nat) : Nat := (Zlib.Trees.treesTU_vals_extra_dbits[i]!).toNat

/-- Exact `extra_blbits` lookup as `Nat`. -/
def extraBlbitsNat (i : Nat) : Nat := (Zlib.Trees.treesTU_vals_extra_blbits[i]!).toNat

theorem extraLbitsNat_le : ∀ i < 286, extraLbitsNat i ≤ 5 := by
  intro i hi
  by_cases h : i < 257
  · simp [extraLbitsNat, h]
  · simp only [extraLbitsNat, h, ↓reduceIte]
    have hall : (List.range 29).all (fun j => decide ((Zlib.Trees.treesTU_vals_extra_lbits[j]!).toNat ≤ 5)) = true := by
      decide
    exact of_decide_eq_true (List.all_eq_true.mp hall (i - 257) (List.mem_range.mpr (by omega)))

theorem extraDbitsNat_le : ∀ i < 30, extraDbitsNat i ≤ 13 := by
  intro i hi
  have hall : (List.range 30).all (fun j => decide ((Zlib.Trees.treesTU_vals_extra_dbits[j]!).toNat ≤ 13)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem extraBlbitsNat_le : ∀ i < 19, extraBlbitsNat i ≤ 7 := by
  intro i hi
  have hall : (List.range 19).all (fun j => decide ((Zlib.Trees.treesTU_vals_extra_blbits[j]!).toNat ≤ 7)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem staticLtreeLen_le : ∀ i < 286, (staticLtreeVals[i]!).2 ≤ 9 := by
  intro i hi
  have hall : (List.range 286).all (fun j => decide ((staticLtreeVals[j]!).2 ≤ 9)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

/-- Enumeration of the three deflate trees (`l_desc`, `d_desc`, `bl_desc`). -/
inductive TreeKind : Type where
  | lit | dist | bl
  deriving DecidableEq

namespace TreeKind

def descOff : TreeKind → Nat | .lit => 2904 | .dist => 2928 | .bl => 2952
def treeOff : TreeKind → Nat | .lit => 212 | .dist => 2504 | .bl => 2748
def elems : TreeKind → Nat | .lit => 286 | .dist => 30 | .bl => 19
def treeCap (tk : TreeKind) : Nat := 2 * tk.elems + 1
def maxLen : TreeKind → Nat | .lit => 15 | .dist => 15 | .bl => 7
def extraBase : TreeKind → Nat | .lit => 257 | .dist => 0 | .bl => 0
def hasStatic : TreeKind → Bool | .lit => true | .dist => true | .bl => false

def extraFn : TreeKind → Nat → Nat
  | .lit => extraLbitsNat
  | .dist => extraDbitsNat
  | .bl => extraBlbitsNat

def staticLenFn : TreeKind → Nat → Nat
  | .lit => fun i => (staticLtreeVals[i]!).2
  | .dist => fun _ => 5
  | .bl => fun _ => 0

theorem descOff_inj {a b : TreeKind} (h : a.descOff = b.descOff) : a = b := by
  cases a <;> cases b <;> simp [descOff] at h ⊢

theorem bounds (tk : TreeKind) :
    2 ≤ tk.elems ∧ tk.elems ≤ 286 ∧ tk.treeCap ≤ 573 ∧
    tk.treeOff % 2 = 0 ∧ tk.treeOff + 4 * tk.treeCap ≤ 2904 ∧
    tk.descOff % 8 = 0 ∧ tk.descOff + 24 ≤ 2976 ∧
    1 ≤ tk.maxLen ∧ tk.maxLen ≤ 15 ∧ tk.elems ≤ 2 ^ tk.maxLen ∧
    tk.extraBase ≤ tk.elems := by
  cases tk <;> decide

theorem extra_le (tk : TreeKind) {i : Nat} (hi : i < tk.elems) : tk.extraFn i ≤ 13 := by
  cases tk with
  | lit => exact Nat.le_trans (extraLbitsNat_le i hi) (by decide)
  | dist => exact extraDbitsNat_le i hi
  | bl => exact Nat.le_trans (extraBlbitsNat_le i hi) (by decide)

theorem extra_base_zero (tk : TreeKind) {i : Nat} (hi : i < tk.extraBase) : tk.extraFn i = 0 := by
  cases tk with
  | lit => simp [extraBase] at hi; simp [extraFn, extraLbitsNat, hi]
  | dist => simp [extraBase] at hi
  | bl => simp [extraBase] at hi

theorem extra_dummy_zero (tk : TreeKind) {i : Nat} (hi : i < 3) : tk.extraFn i = 0 := by
  have h012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases tk <;> rcases h012 with rfl | rfl | rfl <;> decide

theorem staticLen_le (tk : TreeKind) {i : Nat} (hi : i < tk.elems) : tk.staticLenFn i ≤ 9 := by
  cases tk with
  | lit => exact staticLtreeLen_le i hi
  | dist => simp [staticLenFn]
  | bl => simp [staticLenFn]

end TreeKind

/-- Memory witness tying `s->l_desc`/`d_desc`/`bl_desc` to its RO `static_tree_desc`, `extra_*bits`,
and optional `static_*tree` tables in `m`. -/
def TreeDescMemOk (prog : Prog) (m : Mem) (stBid : BlockId) (tk : TreeKind) : Prop :=
  ∃ (sdBid ebBid : BlockId) (sdblk ebblk : Block) (stOpt : Option (BlockId × Block)),
    Sem.readVal prog.tags m stBid (Int64.ofNat tk.descOff) (.ptr ctDataCTy) =
      some (.ptr stBid (Int64.ofNat tk.treeOff)) ∧
    Sem.readVal prog.tags m stBid (Int64.ofNat (tk.descOff + 16))
        (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
      some (.ptr sdBid 0) ∧
    m.blocks sdBid = some sdblk ∧ sdblk.perm = .ro ∧ sdblk.size = 32 ∧
    m.blocks ebBid = some ebblk ∧ ebblk.perm = .ro ∧
    4 * (tk.elems - tk.extraBase) ≤ ebblk.size ∧
    Sem.readVal prog.tags m sdBid 8 (.ptr (.const_ (.typedef "intf" (.int .i32)))) = some (.ptr ebBid 0) ∧
    Sem.readVal prog.tags m sdBid 16 (.int .i32) = some (.int .i32 (BitVec.ofInt 32 tk.extraBase)) ∧
    Sem.readVal prog.tags m sdBid 20 (.int .i32) = some (.int .i32 (BitVec.ofInt 32 tk.elems)) ∧
    Sem.readVal prog.tags m sdBid 24 (.int .i32) = some (.int .i32 (BitVec.ofInt 32 tk.maxLen)) ∧
    (∀ j < tk.elems - tk.extraBase,
      Sem.readVal prog.tags m ebBid (Int64.ofNat (4 * j)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt 32 (tk.extraFn (tk.extraBase + j) : Int)))) ∧
    (match tk.hasStatic, stOpt with
     | false, none =>
       Sem.readVal prog.tags m sdBid 0 (.ptr ctDataConstTy) = some .null
     | true, some (stB, stBlk) =>
       Sem.readVal prog.tags m sdBid 0 (.ptr ctDataConstTy) = some (.ptr stB 0) ∧
       m.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧ 4 * tk.elems ≤ stBlk.size ∧
       ∀ i < tk.elems,
         Sem.readVal prog.tags m stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
           some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i)))
     | _, _ => False)

theorem TreeDescMemOk.congr_stBlk {prog : Prog} {m1 m2 : Mem} {stBid : BlockId} {tk : TreeKind}
    (hother : ∀ b, b ≠ stBid → m2.blocks b = m1.blocks b)
    (hsblk : ∀ blk, m1.blocks stBid = some blk → blk.perm = .rw)
    (hrd0 : Sem.readVal prog.tags m2 stBid (Int64.ofNat tk.descOff) (.ptr ctDataCTy) =
      Sem.readVal prog.tags m1 stBid (Int64.ofNat tk.descOff) (.ptr ctDataCTy))
    (hrd16 : Sem.readVal prog.tags m2 stBid (Int64.ofNat (tk.descOff + 16))
        (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.descOff + 16))
        (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))))
    (h : TreeDescMemOk prog m1 stBid tk) :
    TreeDescMemOk prog m2 stBid tk := by
  rcases h with ⟨sdBid, ebBid, sdblk, ebblk, stOpt, h0, h16, hsd, hsd_ro, hsd_sz,
    heb, heb_ro, heb_sz, h8, h16i, h20, h24, heb_rd, hst⟩
  have hsd_ne : sdBid ≠ stBid := fun heq => by subst heq; have := hsblk sdblk hsd; rw [hsd_ro] at this; cases this
  have heb_ne : ebBid ≠ stBid := fun heq => by subst heq; have := hsblk ebblk heb; rw [heb_ro] at this; cases this
  have hsd_eq := hother sdBid hsd_ne
  have heb_eq := hother ebBid heb_ne
  refine ⟨sdBid, ebBid, sdblk, ebblk, stOpt, hrd0.trans h0, hrd16.trans h16,
    hsd_eq.trans hsd, hsd_ro, hsd_sz, heb_eq.trans heb, heb_ro, heb_sz,
    (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans h8,
    (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans h16i,
    (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans h20,
    (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans h24,
    fun j hj => (readVal_eq_of_blocks_eq prog.tags heb_eq _ _).trans (heb_rd j hj), ?_⟩
  cases hhs : tk.hasStatic <;> cases stOpt
  · simp only [hhs] at hst ⊢
    exact (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans hst
  · simp only [hhs] at hst
  · simp only [hhs] at hst
  · rename_i p
    simp only [hhs] at hst ⊢
    rcases p with ⟨stB, stBlk⟩
    rcases hst with ⟨hs0, hsb, hsb_ro, hsb_sz, hsb_rd⟩
    have hst_ne : stB ≠ stBid := fun heq => by subst heq; have := hsblk stBlk hsb; rw [hsb_ro] at this; cases this
    have hst_eq := hother stB hst_ne
    exact ⟨(readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans hs0, hst_eq.trans hsb, hsb_ro, hsb_sz,
      fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans (hsb_rd i hi)⟩

/-- Construct `TreeDescMemOk` for any `tk : TreeKind` from `InitLibzAllProps` + `LibGlobalsOk` + `DeflateStateInvCore` ptrs. -/
theorem treeDescMemOk_of_init {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {stBid : BlockId} (tk : TreeKind)
    (h : InitLibzAllProps prog gEnv m0 os0) (hlg : LibGlobalsOk prog gEnv m0 os0 m os)
    (b_sld b_sdd b_sbld : BlockId)
    (hsld : gEnv.lookup "static_l_desc" = some (b_sld, staticTreeDescConstTy))
    (hsdd : gEnv.lookup "static_d_desc" = some (b_sdd, staticTreeDescConstTy))
    (hsbld : gEnv.lookup "static_bl_desc" = some (b_sbld, staticTreeDescConstTy))
    (hr_l : tk = .lit →
      Sem.readVal prog.tags m stBid 2904 (.ptr ctDataCTy) = some (.ptr stBid 212) ∧
      Sem.readVal prog.tags m stBid 2920 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
        some (.ptr b_sld 0))
    (hr_d : tk = .dist →
      Sem.readVal prog.tags m stBid 2928 (.ptr ctDataCTy) = some (.ptr stBid 2504) ∧
      Sem.readVal prog.tags m stBid 2944 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
        some (.ptr b_sdd 0))
    (hr_bl : tk = .bl →
      Sem.readVal prog.tags m stBid 2952 (.ptr ctDataCTy) = some (.ptr stBid 2748) ∧
      Sem.readVal prog.tags m stBid 2968 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
        some (.ptr b_sbld 0)) :
    TreeDescMemOk prog m stBid tk := by
  cases tk with
  | lit =>
    obtain ⟨r0, r16⟩ := hr_l rfl
    obtain ⟨b, blk, b_lt, b_el, hl_s, hl_lt, hl_el, hb, hro, _, hsz, _, hr0, hr8, hr16, hr20, hr24⟩ := h.static_l_desc_prop
    obtain ⟨b_lt', blk_lt, hl_lt', hblt, hlt_ro, _, hlt_sz, _, _, hlt_rd⟩ := h.static_ltree_prop
    obtain ⟨b_el', blk_el, hl_el', hbel, hel_ro, _, hel_sz, _, _, hel_rd⟩ := h.extra_lbits_prop
    have hb_eq : b_sld = b := by have := hsld.symm.trans hl_s; injection this with hp; exact (Prod.mk.inj hp).1
    have hlt_eq : b_lt' = b_lt := by have := hl_lt'.symm.trans hl_lt; injection this with hp; exact (Prod.mk.inj hp).1
    have hel_eq : b_el' = b_el := by have := hl_el'.symm.trans hl_el; injection this with hp; exact (Prod.mk.inj hp).1
    subst hb_eq hlt_eq hel_eq
    have heq_sd := (TreesCore.libGlobals_ro_block_eq h hlg hb hro).trans hb.symm
    have heq_lt := (TreesCore.libGlobals_ro_block_eq h hlg hblt hlt_ro).trans hblt.symm
    have heq_el := (TreesCore.libGlobals_ro_block_eq h hlg hbel hel_ro).trans hbel.symm
    refine ⟨b_sld, b_el', blk, blk_el, some (b_lt', blk_lt), r0, r16,
      heq_sd.trans hb, hro, hsz, heq_el.trans hbel, hel_ro, by dsimp only [TreeKind.elems, TreeKind.extraBase]; omega,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr8,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr16,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr20,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr24, ?_, ?_⟩
    · intro j hj
      dsimp only [TreeKind.elems, TreeKind.extraBase] at hj
      obtain ⟨bv, hrv, hbv, _, _⟩ := hel_rd j hj
      have hnn : 0 ≤ Zlib.Trees.treesTU_vals_extra_lbits[j]! := by
        have hall : (List.range 29).all (fun k => decide (0 ≤ Zlib.Trees.treesTU_vals_extra_lbits[k]!)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))
      simp only [TreeKind.extraFn, TreeKind.extraBase, extraLbitsNat, show ¬ (257 + j < 257) by omega,
        ↓reduceIte, show 257 + j - 257 = j by omega, Int.toNat_of_nonneg hnn, ← hbv]
      exact (readVal_eq_of_blocks_eq prog.tags heq_el _ _).trans hrv
    · refine ⟨(readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr0, heq_lt.trans hblt, hlt_ro,
        by dsimp only [TreeKind.elems]; omega, ?_⟩
      intro i hi
      dsimp only [TreeKind.elems] at hi
      obtain ⟨_, dl, _, hrdl, _, hdl, _, _⟩ := hlt_rd i (by omega)
      dsimp only [TreeKind.staticLenFn]
      exact (readVal_eq_of_blocks_eq prog.tags heq_lt _ _).trans (hdl ▸ hrdl)
  | dist =>
    obtain ⟨r0, r16⟩ := hr_d rfl
    obtain ⟨b, blk, b_dt, b_ed, hl_s, hl_dt, hl_ed, hb, hro, _, hsz, _, hr0, hr8, hr16, hr20, hr24⟩ := h.static_d_desc_prop
    obtain ⟨b_dt', blk_dt, hl_dt', hbdt, hdt_ro, _, hdt_sz, _, _, hdt_rd⟩ := h.static_dtree_prop
    obtain ⟨b_ed', blk_ed, hl_ed', hbed, hed_ro, _, hed_sz, _, _, hed_rd⟩ := h.extra_dbits_prop
    have hb_eq : b_sdd = b := by have := hsdd.symm.trans hl_s; injection this with hp; exact (Prod.mk.inj hp).1
    have hdt_eq : b_dt' = b_dt := by have := hl_dt'.symm.trans hl_dt; injection this with hp; exact (Prod.mk.inj hp).1
    have hed_eq : b_ed' = b_ed := by have := hl_ed'.symm.trans hl_ed; injection this with hp; exact (Prod.mk.inj hp).1
    subst hb_eq hdt_eq hed_eq
    have heq_sd := (TreesCore.libGlobals_ro_block_eq h hlg hb hro).trans hb.symm
    have heq_dt := (TreesCore.libGlobals_ro_block_eq h hlg hbdt hdt_ro).trans hbdt.symm
    have heq_ed := (TreesCore.libGlobals_ro_block_eq h hlg hbed hed_ro).trans hbed.symm
    refine ⟨b_sdd, b_ed', blk, blk_ed, some (b_dt', blk_dt), r0, r16,
      heq_sd.trans hb, hro, hsz, heq_ed.trans hbed, hed_ro, by dsimp only [TreeKind.elems, TreeKind.extraBase]; omega,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr8,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr16,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr20,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr24, ?_, ?_⟩
    · intro j hj
      dsimp only [TreeKind.elems, TreeKind.extraBase] at hj
      obtain ⟨bv, hrv, hbv, _, _⟩ := hed_rd j hj
      have hnn : 0 ≤ Zlib.Trees.treesTU_vals_extra_dbits[j]! := by
        have hall : (List.range 30).all (fun k => decide (0 ≤ Zlib.Trees.treesTU_vals_extra_dbits[k]!)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))
      simp only [TreeKind.extraFn, TreeKind.extraBase, extraDbitsNat, Nat.zero_add, Int.toNat_of_nonneg hnn, ← hbv]
      exact (readVal_eq_of_blocks_eq prog.tags heq_ed _ _).trans hrv
    · refine ⟨(readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr0, heq_dt.trans hbdt, hdt_ro,
        by dsimp only [TreeKind.elems]; omega, ?_⟩
      intro i hi
      dsimp only [TreeKind.elems] at hi
      obtain ⟨_, dl, _, hrdl, _, _, hdl5⟩ := hdt_rd i hi
      have hdl_eq : dl = BitVec.ofNat IntKind.u16.bits 5 := BitVec.eq_of_toNat_eq (by simpa using hdl5)
      dsimp only [TreeKind.staticLenFn]
      exact (readVal_eq_of_blocks_eq prog.tags heq_dt _ _).trans (hdl_eq ▸ hrdl)
  | bl =>
    obtain ⟨r0, r16⟩ := hr_bl rfl
    obtain ⟨b, blk, b_ebl, hl_s, hl_ebl, hb, hro, _, hsz, _, hr0, hr8, hr16, hr20, hr24⟩ := h.static_bl_desc_prop
    obtain ⟨b_ebl', blk_ebl, hl_ebl', hbebl, hebl_ro, _, hebl_sz, _, _, hebl_rd⟩ := h.extra_blbits_prop
    have hb_eq : b_sbld = b := by have := hsbld.symm.trans hl_s; injection this with hp; exact (Prod.mk.inj hp).1
    have hebl_eq : b_ebl' = b_ebl := by have := hl_ebl'.symm.trans hl_ebl; injection this with hp; exact (Prod.mk.inj hp).1
    subst hb_eq hebl_eq
    have heq_sd := (TreesCore.libGlobals_ro_block_eq h hlg hb hro).trans hb.symm
    have heq_ebl := (TreesCore.libGlobals_ro_block_eq h hlg hbebl hebl_ro).trans hbebl.symm
    refine ⟨b_sbld, b_ebl', blk, blk_ebl, none, r0, r16,
      heq_sd.trans hb, hro, hsz, heq_ebl.trans hbebl, hebl_ro, by dsimp only [TreeKind.elems, TreeKind.extraBase]; omega,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr8,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr16,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr20,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr24, ?_,
      (readVal_eq_of_blocks_eq prog.tags heq_sd _ _).trans hr0⟩
    intro j hj
    dsimp only [TreeKind.elems, TreeKind.extraBase] at hj
    obtain ⟨bv, hrv, hbv, _, _⟩ := hebl_rd j hj
    have hnn : 0 ≤ Zlib.Trees.treesTU_vals_extra_blbits[j]! := by
      have hall : (List.range 19).all (fun k => decide (0 ≤ Zlib.Trees.treesTU_vals_extra_blbits[k]!)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))
    simp only [TreeKind.extraFn, TreeKind.extraBase, extraBlbitsNat, Nat.zero_add, Int.toNat_of_nonneg hnn, ← hbv]
    exact (readVal_eq_of_blocks_eq prog.tags heq_ebl _ _).trans hrv

/-- Pure helper: `kc bl L = 2 ^ L` + `bl = 0` above `L` implies `kc bl 15 = 2 ^ 15`. -/
theorem kc_extend_15 {bl : Nat → Nat} {L : Nat} (hL : L ≤ 15)
    (hk : kc bl L = 2 ^ L) (hhi : ∀ b, L < b → b ≤ 15 → bl b = 0) :
    kc bl 15 = 2 ^ 15 := by
  unfold kc at hk ⊢
  rw [show (15 + 1 : Nat) = (L + 1) + (15 - L) by omega, rs_split]
  have hzero : rs (fun i => bl (L + 1 + i) * 2 ^ (15 - (L + 1 + i))) (15 - L) = 0 :=
    rs_eq_zero (fun i hi => by rw [hhi (L + 1 + i) (by omega) (by omega), Nat.zero_mul])
  rw [hzero, Nat.add_zero]
  have hpow : rs (fun b => bl b * 2 ^ (15 - b)) (L + 1) =
      2 ^ (15 - L) * rs (fun b => bl b * 2 ^ (L - b)) (L + 1) := by
    rw [← rs_mul]; apply rs_congr; intro b hb
    rw [show 15 - b = (15 - L) + (L - b) by omega, Nat.pow_add]; ac_rfl
  rw [hpow, hk, ← Nat.pow_add, show 15 - L + L = 15 by omega]

theorem repairStep_high {c : Nat → Nat} {L b : Nat} (hL : 1 ≤ L) (hb : L < b) :
    repairStep L c b = c b := by
  unfold repairStep updC
  have hle : deepest c (L - 1) ≤ L - 1 := deepest_le c (L - 1)
  have h1 : b ≠ L := by omega
  have h2 : b ≠ deepest c (L - 1) + 1 := by omega
  have h3 : b ≠ deepest c (L - 1) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

theorem repairIter_high {L b : Nat} (hL : 1 ≤ L) (hb : L < b) :
    ∀ M c, repairIter L M c b = c b
  | 0, _ => rfl
  | M + 1, c => (repairIter_high hL hb M (repairStep L c)).trans (repairStep_high hL hb)

def nLeavesPrefix (H : Nat → Nat) (hm maxc h : Nat) : Nat :=
  rs (fun i => if H (hm + 1 + i) ≤ maxc then 1 else 0) (h - (hm + 1))

theorem nLeavesPrefix_step {H : Nat → Nat} {hm maxc h : Nat} (hh : hm + 1 < h) :
    nLeavesPrefix H hm maxc h =
      nLeavesPrefix H hm maxc (h - 1) + (if H (h - 1) ≤ maxc then 1 else 0) := by
  unfold nLeavesPrefix
  rw [show h - (hm + 1) = (h - 1 - (hm + 1)) + 1 by omega, rs_succ,
    show hm + 1 + (h - 1 - (hm + 1)) = h - 1 by omega]

theorem nLeavesPrefix_pos_lt {H : Nat → Nat} {hm maxc h : Nat} (hpos : 0 < nLeavesPrefix H hm maxc h) :
    hm + 1 < h := by
  apply Classical.byContradiction; intro hle
  have hz : h - (hm + 1) = 0 := by omega
  unfold nLeavesPrefix at hpos; rw [hz, rs_zero] at hpos; omega

theorem nLeavesPrefix_zero_none {H : Nat → Nat} {hm maxc h : Nat}
    (hz : nLeavesPrefix H hm maxc h = 0) :
    ∀ q, hm < q → q < h → maxc < H q := by
  intro q hq1 hq2
  apply Classical.byContradiction; intro hle
  have h1 := le_rs (F := fun i => if H (hm + 1 + i) ≤ maxc then 1 else 0) (n := h - (hm + 1))
    (i := q - (hm + 1)) (by omega)
  rw [show hm + 1 + (q - (hm + 1)) = q by omega, ite_eq_left (by omega)] at h1
  unfold nLeavesPrefix at hz; omega

theorem countBefore_eq_rs (f : Nat → Nat) (b : Nat) :
    ∀ n, countBefore f b n = rs (fun i => if f i = b then 1 else 0) n
  | 0 => rfl
  | n + 1 => by rw [countBefore_succ, rs_succ, countBefore_eq_rs f b n]

theorem _root_.Zlib.Proof.Math.Trees.PShape.J_le_maxc {H : Nat → Nat} {hm J elems maxc : Nat}
    (S : PShape H hm J elems maxc) : J ≤ maxc := by
  have hm_eq := S.hm_eq
  have hmc_lt := S.maxc_lt
  have hJ1 := S.J1
  have hpart : ∀ i < 2 * J + 1,
      (if elems ≤ H (hm + i) then 1 else 0) + (if H (hm + i) ≤ maxc then 1 else 0) = 1 := by
    intro i hi
    rcases S.kind (hm + i) (by omega) (by omega) with h1 | h1
    · rw [ite_eq_right (by omega), ite_eq_left h1]
    · rw [ite_eq_left h1.1, ite_eq_right (by omega)]
  have hsum : 2 * J + 1 =
      rs (fun i => if elems ≤ H (hm + i) then 1 else 0) (2 * J + 1) +
      rs (fun i => if H (hm + i) ≤ maxc then 1 else 0) (2 * J + 1) := by
    rw [← rs_add, rs_congr hpart, rs_const]; omega
  have hint := S.internal_sum (fun _ => 1)
  rw [rs_const, Nat.one_mul] at hint
  have hleaf : rs (fun i => if H (hm + i) ≤ maxc then 1 else 0) (2 * J + 1) = nLeaves H hm J maxc := by
    rw [show 2 * J + 1 = 1 + 2 * J by omega, rs_split, rs_succ, rs_zero, Nat.zero_add]
    rw [Nat.add_zero, ite_eq_right (by rw [S.root]; omega), Nat.zero_add]
    unfold nLeaves; exact rs_congr (fun i _ => by rw [show hm + (1 + i) = hm + 1 + i by omega])
  have hle := nLeaves_le S
  omega

theorem _root_.Zlib.Proof.Math.Trees.PShape.lt_treeCap {H : Nat → Nat} {hm J maxc : Nat} {tk : TreeKind}
    (S : PShape H hm J tk.elems maxc) {q : Nat} (h1 : hm ≤ q) (h2 : q < HEAP_SIZE) :
    H q < tk.treeCap := by
  have hJ := S.J_le_maxc; have hmc := S.maxc_lt
  have hcap : tk.treeCap = 2 * tk.elems + 1 := rfl
  rcases S.kind q h1 h2 with h' | h' <;> omega

theorem _root_.Zlib.Proof.Math.Trees.PShape.dadP_lt_treeCap {H : Nat → Nat} {hm J maxc : Nat} {tk : TreeKind}
    (S : PShape H hm J tk.elems maxc) {q : Nat} (_h1 : hm + 1 ≤ q) (_h2 : q < HEAP_SIZE) :
    dadP tk.elems q < tk.treeCap := by
  have hJ := S.J_le_maxc; have hmc := S.maxc_lt; have hm_eq := S.hm_eq
  have hH : HEAP_SIZE = 573 := rfl
  have hcap : tk.treeCap = 2 * tk.elems + 1 := rfl
  unfold dadP; omega

open Classical in
theorem _root_.Zlib.Proof.Math.Trees.PShape.leaf_sum64 {H : Nat → Nat} {hm J elems maxc : Nat}
    (S : PShape H hm J elems maxc) (F : Nat → BitVec 64) :
    rs64 (fun i => if H (hm + 1 + i) ≤ maxc then F (H (hm + 1 + i)) else 0#64) (2 * J) =
      rs64 (fun v => if ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = v then F v else 0#64) (maxc + 1) := by
  have hrec : ∀ k ≤ 2 * J,
      rs64 (fun i => if H (hm + 1 + i) ≤ maxc then F (H (hm + 1 + i)) else 0#64) k =
        rs64 (fun v => if ∃ i < k, H (hm + 1 + i) = v then F v else 0#64) (maxc + 1) := by
    intro k
    induction k with
    | zero => intro _; simp only [rs64_zero]; exact (rs64_eq_zero (fun _ _ => by simp)).symm
    | succ k ih =>
      intro hk
      rw [rs64_succ, ih (by omega)]
      by_cases hle : H (hm + 1 + k) ≤ maxc
      · rw [ite_eq_left hle]
        have hfresh : ¬ ∃ i < k, H (hm + 1 + i) = H (hm + 1 + k) := by
          rintro ⟨i, hi, heq⟩; have hm_eq := S.hm_eq
          have := S.inj (hm + 1 + i) (hm + 1 + k) (by omega) (by omega) (by omega) (by omega) heq; omega
        symm
        refine rs64_update_add (k := H (hm + 1 + k)) (d := F (H (hm + 1 + k))) (by omega) ?_
        intro v hv
        by_cases heqv : v = H (hm + 1 + k)
        · subst heqv; rw [ite_eq_left ⟨k, by omega, rfl⟩, ite_eq_left rfl, ite_eq_right hfresh, BitVec.zero_add]
        · rw [ite_eq_right heqv]
          by_cases hex : ∃ i < k, H (hm + 1 + i) = v
          · obtain ⟨i, hi, he⟩ := hex; rw [ite_eq_left ⟨i, by omega, he⟩, ite_eq_left ⟨i, hi, he⟩]
          · have hnex : ¬ ∃ i < k + 1, H (hm + 1 + i) = v := by
              rintro ⟨i, hi, he⟩; by_cases e : i = k
              · subst e; exact heqv he.symm
              · exact hex ⟨i, by omega, he⟩
            rw [ite_eq_right hnex, ite_eq_right hex]
      · rw [ite_eq_right hle, BitVec.add_zero]
        apply rs64_congr; intro v _
        have hiff : (∃ i < k, H (hm + 1 + i) = v) ↔ (∃ i < k + 1, H (hm + 1 + i) = v) := by
          constructor
          · rintro ⟨i, hi, he⟩; exact ⟨i, by omega, he⟩
          · rintro ⟨i, hi, he⟩; by_cases e : i = k
            · subst e; omega
            · exact ⟨i, by omega, he⟩
        by_cases h1 : ∃ i < k, H (hm + 1 + i) = v
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]
  rw [hrec (2 * J) (Nat.le_refl _)]
  apply rs64_congr; intro v _
  have hm_eq := S.hm_eq
  have hiff : (∃ i < 2 * J, H (hm + 1 + i) = v) ↔ (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = v) := by
    constructor
    · rintro ⟨i, hi, he⟩; exact ⟨hm + 1 + i, by omega, by omega, he⟩
    · rintro ⟨q, h1, h2, he⟩; exact ⟨q - (hm + 1), by omega, by rw [show hm + 1 + (q - (hm + 1)) = q by omega]; exact he⟩
  by_cases h1 : ∃ i < 2 * J, H (hm + 1 + i) = v
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]

def mkClamped (H : Nat → Nat) (hm J elems L : Nat) : Nat → Nat :=
  let rec go : Nat → (Nat → Nat) → (Nat → Nat)
    | 0, f => f
    | i + 1, f =>
      let f' := go i f
      let nd := H (hm + 1 + i)
      let d := min (f' (dadP elems (hm + 1 + i)) + 1) L
      fun x => if x = nd then d else f' x
  go (2 * J) (fun _ => 0)

theorem mkClamped_spec {H : Nat → Nat} {hm J elems maxc L : Nat}
    (S : PShape H hm J elems maxc) :
    Clamped H hm J elems L (mkClamped H hm J elems L) := by
  have hm_eq := S.hm_eq
  have hstab : ∀ k' k, k ≤ k' → k' ≤ 2 * J → ∀ q, hm ≤ q → q ≤ hm + k →
      mkClamped.go H hm elems L k' (fun _ => 0) (H q) = mkClamped.go H hm elems L k (fun _ => 0) (H q) := by
    intro k'
    induction k' with
    | zero => intro k hk _ _ _ _; obtain rfl : k = 0 := (by omega); rfl
    | succ k' ih =>
      intro k hk hk' q hq1 hq2
      by_cases e : k = k' + 1
      · subst k; rfl
      · simp only [mkClamped.go]
        have hne : H q ≠ H (hm + 1 + k') := fun heq => by
          have := S.inj q (hm + 1 + k') (by omega) (by omega) (by omega) (by omega) heq; omega
        rw [ite_eq_right hne]; exact ih k (by omega) (by omega) q hq1 hq2
  have hgo : ∀ k ≤ 2 * J,
      let f := mkClamped.go H hm elems L k (fun _ => 0)
      f (H hm) = 0 ∧
      (∀ i < k, f (H (hm + 1 + i)) = min (f (dadP elems (hm + 1 + i)) + 1) L) := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨_, hstep⟩ := ih (by omega)
      refine ⟨hstab (k + 1) 0 (Nat.zero_le _) hk hm (Nat.le_refl _) (by omega), fun i hi => ?_⟩
      by_cases e : i = k
      · subst i
        simp only [mkClamped.go, ite_eq_left rfl]
        obtain ⟨q, hq1, hq2, hq_eq⟩ := S.appears ((2 * J - 1 - k) / 2) (by omega)
        have hH : HEAP_SIZE = 573 := rfl
        have hdad_eq : dadP elems (hm + 1 + k) = H q := by rw [S.dadP_eq k (by omega), ← hq_eq]
        rw [hdad_eq]
        have hne : H q ≠ H (hm + 1 + k) := fun heq => by
          have := S.inj q (hm + 1 + k) (by omega) (by omega) (by omega) (by omega) heq; omega
        rw [ite_eq_right hne]
      · rw [hstab (k + 1) k (by omega) hk (hm + 1 + i) (by omega) (by omega), hstep i (by omega)]
        obtain ⟨q, hq1, hq2, hq_eq⟩ := S.appears ((2 * J - 1 - i) / 2) (by omega)
        have hH : HEAP_SIZE = 573 := rfl
        have hdad_eq : dadP elems (hm + 1 + i) = H q := by rw [S.dadP_eq i (by omega), ← hq_eq]
        rw [hdad_eq, hstab (k + 1) k (by omega) hk q hq1 (by omega)]
  exact ⟨(hgo (2 * J) (Nat.le_refl _)).1, (hgo (2 * J) (Nat.le_refl _)).2⟩

theorem genBitlen_pass3_counts {H lenFinal blFinal : Nat → Nat} {hm J elems maxc L hVal : Nat}
    (S : PShape H hm J elems maxc) (_hL : L ≤ 15)
    (hbl_hi : ∀ b, L < b → b ≤ 15 → blFinal b = 0)
    (hlen_le : ∀ i ≤ maxc, lenFinal i ≤ L)
    (hlen_iff : ∀ i ≤ maxc, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenFinal i)
    (hnone : ∀ q, hm < q → q < hVal → maxc < H q)
    (hh1 : hm + 1 ≤ hVal) (_hh2 : hVal ≤ HEAP_SIZE)
    (hcnt : ∀ b, 0 < b → b ≤ L →
      rs (fun q => if hVal ≤ q ∧ H q ≤ maxc ∧ lenFinal (H q) = b then 1 else 0) HEAP_SIZE = blFinal b) :
    ∀ b, 1 ≤ b → b ≤ 15 → countBefore lenFinal b (maxc + 1) = blFinal b := by
  intro b hb1 hb15
  rw [countBefore_eq_rs]
  have hm_eq := S.hm_eq
  by_cases hbL : b ≤ L
  · classical
    have h1 := S.leaf_sum (fun v => ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = v) (fun _ _ => Iff.rfl)
      (fun v => if lenFinal v = b then 1 else 0)
    have h2 : rs (fun i => if lenFinal i = b then 1 else 0) (maxc + 1) =
        rs (fun v => if ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = v then (if lenFinal v = b then 1 else 0) else 0) (maxc + 1) := by
      apply rs_congr; intro i hi
      by_cases hex : ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i
      · rw [ite_eq_left hex]
      · rw [ite_eq_right hex]
        have h0 : lenFinal i = 0 := by
          have hn1 : ¬ (1 ≤ lenFinal i) := fun h1 => hex ((hlen_iff i (by omega)).mpr h1)
          omega
        rw [ite_eq_right (by omega)]
    rw [h2, ← h1, ← hcnt b (by omega) hbL, show (HEAP_SIZE : Nat) = (hm + 1) + 2 * J by omega, rs_split]
    have hz : rs (fun q => if hVal ≤ q ∧ H q ≤ maxc ∧ lenFinal (H q) = b then 1 else 0) (hm + 1) = 0 :=
      rs_eq_zero (fun q hq => by rw [ite_eq_right (fun hc => by omega)])
    rw [hz, Nat.zero_add]
    apply rs_congr; intro i hi
    by_cases hge : hVal ≤ hm + 1 + i
    · by_cases hl : H (hm + 1 + i) ≤ maxc
      · by_cases he : lenFinal (H (hm + 1 + i)) = b
        · rw [ite_eq_left hl, ite_eq_left he, ite_eq_left ⟨hge, hl, he⟩]
        · rw [ite_eq_left hl, ite_eq_right he, ite_eq_right (fun hc => he hc.2.2)]
      · rw [ite_eq_right hl, ite_eq_right (fun hc => hl hc.2.1)]
    · have hgt := hnone (hm + 1 + i) (by omega) (by omega)
      rw [ite_eq_right (by omega), ite_eq_right (fun hc => hge hc.1)]
  · rw [hbl_hi b (by omega) hb15]
    apply rs_eq_zero; intro i hi
    have := hlen_le i (by omega)
    rw [ite_eq_right (by omega)]

theorem deepest_unique {c : Nat → Nat} {b k : Nat} (hbk : b ≤ k) (hb : c b ≠ 0)
    (hzero : ∀ j, b < j → j ≤ k → c j = 0) : deepest c k = b := by
  induction k with
  | zero => obtain rfl : b = 0 := (by omega); rfl
  | succ k ih =>
    unfold deepest
    by_cases e : b = k + 1
    · subst b; rw [ite_eq_left hb]
    · rw [ite_eq_right (fun hc => hc (hzero (k + 1) (by omega) (Nat.le_refl _)))]
      exact ih (by omega) (fun j h1 h2 => hzero j h1 (by omega))

theorem deepest_congr {c1 c2 : Nat → Nat} : ∀ k, (∀ b ≤ k, c1 b = c2 b) → deepest c1 k = deepest c2 k
  | 0, _ => rfl
  | k + 1, h => by
    unfold deepest; rw [h (k + 1) (Nat.le_refl _)]
    split
    · rfl
    · exact deepest_congr k (fun b hb => h b (by omega))

theorem repairStep_congr {c1 c2 : Nat → Nat} {L : Nat} (h : ∀ b ≤ L, c1 b = c2 b) :
    ∀ b ≤ L, repairStep L c1 b = repairStep L c2 b := by
  intro b hb
  by_cases hL0 : L = 0
  · subst L; obtain rfl : b = 0 := by omega
    simp [repairStep, deepest, updC, h 0 (Nat.le_refl _)]
  · have hdp : deepest c1 (L - 1) = deepest c2 (L - 1) := deepest_congr (L - 1) (fun j hj => h j (by omega))
    let d := deepest c2 (L - 1)
    have hd : d ≤ L - 1 := deepest_le c2 (L - 1)
    unfold repairStep updC
    rw [hdp]
    simp only [d, h d (by omega), h (d + 1) (by omega), h L (Nat.le_refl _), h b hb]

theorem repairIter_congr {L : Nat} : ∀ M {c1 c2 : Nat → Nat},
    (∀ b ≤ L, c1 b = c2 b) → ∀ b ≤ L, repairIter L M c1 b = repairIter L M c2 b
  | 0, _, _, h, b, hb => h b hb
  | M + 1, _, _, h, b, hb => repairIter_congr M (repairStep_congr h) b hb

/-- Evaluate integer binary comparison whose `usualArith` is `.u32` (`unsigned` comparisons). -/
theorem vcBin_u32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 t2 : CTy}
    {a b : Nat} {K : Val → CTy → Prop}
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    (ht1 : t1.intKind?.isSome = true) (ht2 : t2.intKind?.isSome = true)
    (hua : IntKind.usualArith k1 k2 = .u32)
    (ha : valIntNum k1 bv1 = (a : Int)) (hb : valIntNum k2 bv2 = (b : Int))
    (ha_r : a < 2 ^ 32) (hb_r : b < 2 ^ 32)
    (hk : K (.int .i32 (if Sem.cmpOrd op (a : Int) (b : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) t2 K := by
  obtain ⟨k1', hk1'⟩ := Option.isSome_iff_exists.mp ht1
  obtain ⟨k2', hk2'⟩ := Option.isSome_iff_exists.mp ht2
  have hofNat : ∀ (n : Nat), n < 2 ^ 32 →
      (@BitVec.toNat IntKind.u32.bits (BitVec.ofInt IntKind.u32.bits (n : Int))) = n := by
    intro n hn
    change (BitVec.ofInt 32 (n : Int)).toNat = n
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold vcBinary; rw [hk1', hk2']; unfold vcIntBinOp
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; rw [hua, ha, hb]; dsimp only [valIntNum]
     simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
       hofNat a ha_r, hofNat b hb_r]
     exact ⟨trivial, hk⟩)

/-- Evaluate `baseExpr[idxExpr]` where `idxExpr` may mutate registers (e.g. `s->heap[--h]`, `s->sym_buf[sx++]`). -/
theorem vcExprR_arr_elem_mut
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr : CExpr}
    {b : BlockId} {baseOff idx elemSz : Nat} {el : CTy} {blk : Block} {rv : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hnonArr : ∀ e n, el.unqual ≠ .array e n) (hsz : sizeofTy prog.tags el = elemSz) (hszPos : 1 ≤ elemSz)
    (hnonAgg : isNonAggRvalTy el = true)
    (hb : s.mem.blocks b = some blk)
    (hbounds : baseOff + elemSz * idx + elemSz ≤ blk.size) (hlim : baseOff + elemSz * idx < 2 ^ 63)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2.mem = s.mem ∧ mh2 = [] ∧
      (∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int)) ∧
      K rv el.decay s2 mv2 [])
    (hrd : Sem.readVal prog.tags s.mem b (Int64.ofNat (baseOff + elemSz * idx)) el = some rv) :
    vcExprR prog cfg contracts baseEnv s [] [] (.index baseExpr idxExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb hrd
  rw [vcExprR_index_mk]
  refine vcExprR_mono ?_ hbase
  rintro p pty s1 mv1 mh1 ⟨rfl, hpty, rfl, rfl, rfl⟩
  refine vcExprR_mono ?_ hidx
  rintro iv ity s2 mv2 mh2 ⟨hmem2, rfl, ⟨ik, ibv, rfl, hival⟩, hk⟩
  dsimp only at hmem2
  rw [hpty]
  have hvi : Sem.valAsInt? (.int ik ibv) = some (ik, (idx : Int)) := by
    unfold Sem.valAsInt?; dsimp only; rw [hival]
  rw [hvi]
  have hbase_i : (Int64.ofNat baseOff).toInt = (baseOff : Int) := TreesBuild.int64_ofNat_toInt baseOff (by omega)
  have hmul_eq : (idx : Int) * (elemSz : Int) = ((elemSz * idx : Nat) : Int) := by
    rw [Nat.mul_comm]; push_cast; rfl
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags s2.mem (.ptr b (Int64.ofNat baseOff)) el (idx : Int) =
      some (.ptr b (Int64.ofNat (baseOff + elemSz * idx))) := by
    rw [hmem2]
    unfold Sem.evalPtrAdd
    by_cases hz : ((idx : Int) == 0 && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]
      have hi0 : idx = 0 := by simp at hz; omega
      subst hi0; simp
    · have hzf : ((idx : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, hb, hsz, bind, Option.bind, guard, pure, Pure.pure]
      rw [hbase_i, show max (1 : Int) (elemSz : Int) = (elemSz : Int) by omega]
      have h1 : (0 : Int) ≤ (baseOff : Int) + (idx : Int) * (elemSz : Int) := by omega
      have h2 : (baseOff : Int) + (idx : Int) * (elemSz : Int) ≤ (blk.size : Int) := by omega
      simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte]
      congr 2
      have hsum : (baseOff : Int) + (idx : Int) * (elemSz : Int) = ((baseOff + elemSz * idx : Nat) : Int) := by omega
      rw [hsum]; exact int64_ofInt_natCast_b (baseOff + elemSz * idx)
  dsimp only
  rw [hptrAdd]
  unfold vcReadHeapPlace
  cases hu : el.unqual with
  | array e n => exact False.elim (hnonArr e n hu)
  | _ =>
    dsimp only
    refine ⟨hnonAgg, ⟨blk, hmem2 ▸ hb⟩, (fun _ hp => by cases hp), ?_⟩
    rw [hmem2, hrd]; exact hk

theorem vcCast_ptr_bind {m : Mem} {el : CTy} {v : Val} {K : Val → Prop}
    (hv : v = .null ∨ ∃ b off, v = .ptr b off) (hk : K v) :
    vcCast m (.ptr el) v fun cv _ => ValScalarTyped (.ptr el) cv ∧ vcBindVal cv K := by
  rcases hv with rfl | ⟨b, off, rfl⟩
  · dsimp only [vcCast, vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, ValScalarTyped, vcBindVal]
    exact ⟨Or.inl rfl, hk⟩
  · dsimp only [vcCast, vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, ValScalarTyped, vcBindVal]
    exact ⟨Or.inr ⟨b, off, rfl⟩, fun _ hr => hr ▸ hk⟩

theorem vcCast_mono_k {m : Mem} {ty : CTy} {v : Val} {K1 K2 : Val → CTy → Prop}
    (himp : ∀ cv ct, K1 cv ct → K2 cv ct) (h : vcCast m ty v K1) : vcCast m ty v K2 := by
  unfold vcCast at h ⊢
  cases hp : vcPureCast? ty v with
  | some rv => rw [hp] at h; exact himp _ _ h
  | none =>
    rw [hp] at h
    cases hc : Sem.castVal m ty v with
    | none => rw [hc] at h; exact False.elim h
    | some rv => rw [hc] at h; exact himp _ _ h

/-- Evaluate `x = rhs` (discard) when `rhs` mutates some OTHER register(s) (e.g. `m = s->heap[--h]`, `lc = s->sym_buf[sx++]`). -/
theorem vcD_var_assign_eq_mut
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {x : String} {rhs : CExpr} {oldV : Val} {lty : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (oldV, lty))
    (hnc : lty.isConst = false)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv _ s1 mv1 mh1 =>
      x ∉ mv1 ∧ s1.regs.lookup x = some (oldV, lty) ∧
      vcCast s1.mem lty rv fun c _ => ValScalarTyped lty c ∧
        K { s1 with regs := s1.regs.set x c lty } (x :: mv1) mh1) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.var x) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_var_mk, hl, vcDiscardAssignVarCont_some]
  refine vcExprR_mono ?_ hrhs
  rintro rv _ s1 mv1 mh1 ⟨hnotmem, hl1, hcast⟩
  refine ⟨hnotmem, hnc, ?_⟩
  rcases s1 with ⟨r1, stk1, m1, os1⟩
  dsimp only at hl1 hcast
  rw [hl1, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_mono_k (fun c _ ⟨htyp, hk⟩ => ⟨htyp, ?_⟩) hcast
  cases c <;> simp only [vcBindVal] <;> first | (intro _ he; subst he; exact hk) | exact hk

/-! ## 2. Function 12: `gen_bitlen` Pre/Post & Loop Annotations -/

def GenBitlenModByte (tk : TreeKind) (maxCode : Nat) (off : Nat) : Prop :=
  (∃ i < tk.treeCap, (i ≤ maxCode ∨ tk.elems ≤ i) ∧ tk.treeOff + 4 * i + 2 ≤ off ∧ off < tk.treeOff + 4 * i + 4) ∨
  (2976 ≤ off ∧ off < 3008) ∨
  (5912 ≤ off ∧ off < 5920) ∨
  (5920 ≤ off ∧ off < 5928)

def GenBitlenPre (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (stBid : BlockId) (sblk : Block) (tk : TreeKind)
    (hm J maxCode : Nat) (H freq : Nat → Nat) (optLen0 staticLen0 : BitVec 64),
    args = [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    TreeDescMemOk prog m stBid tk ∧
    PShape H hm J tk.elems maxCode ∧
    Sem.readVal prog.tags m stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) ∧
    Sem.readVal prog.tags m stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) ∧
    Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0) ∧
    Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
    (∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q)))) ∧
    (∀ q, hm < q → q < HEAP_SIZE →
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q)))) ∧
    (∀ i ≤ maxCode, (¬ ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) →
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 0#16)) ∧
    (∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i)))) ∧
    (∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))

def GenBitlenPost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (stBid : BlockId) (tk : TreeKind)
    (hm J maxCode : Nat) (H freq : Nat → Nat) (optLen0 staticLen0 : BitVec 64)
    (cl blFinal lenFinal : Nat → Nat),
    args = [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] ∧
    Sem.readVal prog.tags m stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) ∧
    Sem.readVal prog.tags m stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) ∧
    Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0) ∧
    Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
    (∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q)))) ∧
    (∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i)))) ∧
    PShape H hm J tk.elems maxCode ∧
    Clamped H hm J tk.elems tk.maxLen cl ∧
    blFinal = repairIter tk.maxLen (ovfC H hm J tk.elems tk.maxLen cl / 2) (blC H hm J maxCode cl) ∧
    BlkMut m m' stBid (GenBitlenModByte tk maxCode) ∧
    blFinal 0 = 0 ∧ (∀ b, tk.maxLen < b → b ≤ 15 → blFinal b = 0) ∧
    kc blFinal tk.maxLen = 2 ^ tk.maxLen ∧ kc blFinal 15 = 2 ^ 15 ∧
    (∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFinal b)))) ∧
    (∀ i ≤ maxCode, lenFinal i ≤ tk.maxLen ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFinal i)))) ∧
    (∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenFinal i) ∧
    (∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
    (∀ b, 1 ≤ b → b ≤ 15 → countBefore lenFinal b (maxCode + 1) = blFinal b) ∧
    (ovfC H hm J tk.elems tk.maxLen cl = 0 →
      ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) → lenFinal i = cl i) ∧
    (0 < ovfC H hm J tk.elems tk.maxLen cl →
      ∀ q1 q2, hm < q1 → q1 < q2 → q2 < HEAP_SIZE → H q1 ≤ maxCode → H q2 ≤ maxCode →
        lenFinal (H q1) ≤ lenFinal (H q2)) ∧
    Sem.readVal prog.tags m' stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ lenFinal i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (lenFinal i + tk.extraFn i) else 0#64)
        (maxCode + 1))) ∧
    Sem.readVal prog.tags m' stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if 1 ≤ lenFinal i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64)
        (maxCode + 1) else 0#64))

def genBitlenRegs (stBid ebBid : BlockId) (tk : TreeKind) (maxCode : Nat)
    (stVal r_h r_n r_m r_bits r_xbits r_f r_ovf : Val) : RegEnv :=
  [("overflow", r_ovf, .int .i32),
   ("f", r_f, .typedef "ush" (.int .u16)),
   ("xbits", r_xbits, .int .i32),
   ("bits", r_bits, .int .i32),
   ("m", r_m, .int .i32),
   ("n", r_n, .int .i32),
   ("h", r_h, .int .i32),
   ("max_length", .int .i32 (BitVec.ofInt IntKind.i32.bits tk.maxLen), .int .i32),
   ("base", .int .i32 (BitVec.ofInt IntKind.i32.bits tk.extraBase), .int .i32),
   ("extra", .ptr ebBid 0, .ptr (.const_ (.typedef "intf" (.int .i32)))),
   ("stree", stVal, .ptr ctDataConstTy),
   ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
   ("tree", .ptr stBid (Int64.ofNat tk.treeOff), .ptr ctDataCTy),
   ("desc", .ptr stBid (Int64.ofNat tk.descOff), .ptr (.typedef "tree_desc" (.structTy "tree_desc_s"))),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]

theorem genBitlenRegs_inj_full {st1 st2 eb1 eb2 : BlockId} {tk1 tk2 : TreeKind} {mc1 mc2 : Nat}
    {sv1 sv2 h1 h2 n1 n2 m1 m2 b1 b2 x1 x2 f1 f2 o1 o2 : Val}
    (hmc1 : mc1 < 286) (hmc2 : mc2 < 286)
    (heq : genBitlenRegs st1 eb1 tk1 mc1 sv1 h1 n1 m1 b1 x1 f1 o1 =
           genBitlenRegs st2 eb2 tk2 mc2 sv2 h2 n2 m2 b2 x2 f2 o2) :
    st1 = st2 ∧ eb1 = eb2 ∧ tk1 = tk2 ∧ mc1 = mc2 ∧ sv1 = sv2 ∧
    h1 = h2 ∧ n1 = n2 ∧ m1 = m2 ∧ b1 = b2 ∧ x1 = x2 ∧ f1 = f2 ∧ o1 = o2 := by
  unfold genBitlenRegs at heq
  injection heq with h_o heq; injection heq with h_f heq; injection heq with h_x heq
  injection heq with h_b heq; injection heq with h_m heq; injection heq with h_n heq
  injection heq with h_h heq; injection heq with _ heq; injection heq with _ heq
  injection heq with h_eb heq; injection heq with h_sv heq; injection heq with h_mc heq
  injection heq with _ heq; injection heq with h_ds heq; injection heq with h_s _
  have ho : o1 = o2 := by injection h_o with _ h1; injection h1 with ho _
  have hf : f1 = f2 := by injection h_f with _ h1; injection h1 with hf _
  have hx : x1 = x2 := by injection h_x with _ h1; injection h1 with hx _
  have hb : b1 = b2 := by injection h_b with _ h1; injection h1 with hb _
  have hm : m1 = m2 := by injection h_m with _ h1; injection h1 with hm _
  have hn : n1 = n2 := by injection h_n with _ h1; injection h1 with hn _
  have hh : h1 = h2 := by injection h_h with _ h1; injection h1 with hh _
  have hst : st1 = st2 := by injection h_s with _ h1; injection h1 with h2 _; injection h2
  have heb : eb1 = eb2 := by injection h_eb with _ h1; injection h1 with h2 _; injection h2
  have hsv : sv1 = sv2 := by injection h_sv with _ h1; injection h1 with hsv _
  have hmc : mc1 = mc2 := by
    injection h_mc with _ h1; injection h1 with h2 _; injection h2 with _ hbv
    have hti := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  have htk : tk1 = tk2 := by
    injection h_ds with _ h1; injection h1 with h2 _; injection h2 with _ hoff
    have hti := congrArg Int64.toInt hoff
    have b1 := tk1.bounds; have b2 := tk2.bounds
    rw [TreesBuild.int64_ofNat_toInt tk1.descOff (by omega), TreesBuild.int64_ofNat_toInt tk2.descOff (by omega)] at hti
    exact TreeKind.descOff_inj (by omega)
  exact ⟨hst, heb, htk, hmc, hsv, hh, hn, hm, hb, hx, hf, ho⟩

theorem genBitlenRegs_inj {st1 st2 eb1 eb2 : BlockId} {tk1 tk2 : TreeKind} {mc1 mc2 : Nat}
    {sv1 sv2 h1 h2 n1 n2 m1 m2 b1 b2 x1 x2 f1 f2 o1 o2 : Val}
    (hmc1 : mc1 < 286) (hmc2 : mc2 < 286)
    (heq : genBitlenRegs st1 eb1 tk1 mc1 sv1 h1 n1 m1 b1 x1 f1 o1 =
           genBitlenRegs st2 eb2 tk2 mc2 sv2 h2 n2 m2 b2 x2 f2 o2) :
    st1 = st2 ∧ eb1 = eb2 ∧ tk1 = tk2 ∧ mc1 = mc2 ∧ sv1 = sv2 := by
  have ⟨h1, h2, h3, h4, h5, _⟩ := genBitlenRegs_inj_full hmc1 hmc2 heq
  exact ⟨h1, h2, h3, h4, h5⟩

def gbLoop0Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 n s1 =>
    ∃ (stBid ebBid : BlockId) (sblk : Block) (tk : TreeKind) (maxCode bits : Nat) (stVal : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧ maxCode < tk.elems ∧
      s0.regs = genBitlenRegs stBid ebBid tk maxCode stVal .undef .undef .undef .undef .undef .undef (.int .i32 0) ∧
      s1.regs = genBitlenRegs stBid ebBid tk maxCode stVal .undef .undef .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits bits)) .undef .undef (.int .i32 0) ∧
      bits ≤ 16 ∧ n = 16 - bits ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      BlkMut s0.mem s1.mem stBid (fun i => 2976 ≤ i ∧ i < 3008) ∧
      ∀ b < bits, Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) = some (.int .u16 0#16)
  meas := fun s =>
    match s.regs.lookup "bits" with
    | some (.int .i32 bv, _) => 16 - bv.toInt.toNat
    | _ => 0 }

def gbLoop1Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 n s1 =>
    ∃ (stBid ebBid : BlockId) (sblk : Block) (tk : TreeKind)
      (hm J maxCode hVal ovf : Nat) (H freq cl : Nat → Nat) (optLen0 staticLen0 : BitVec 64)
      (stVal r_n r_bits r_xbits r_f : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      (match tk.hasStatic with
       | false => stVal = .null
       | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ s0.mem.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
           4 * tk.elems ≤ stBlk.size ∧
           ∀ i < tk.elems, Sem.readVal prog.tags s0.mem stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
             some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i)))) ∧
      (∃ ebblk, s0.mem.blocks ebBid = some ebblk ∧ ebblk.perm = .ro ∧ 4 * (tk.elems - tk.extraBase) ≤ ebblk.size ∧
        ∀ j < tk.elems - tk.extraBase,
          Sem.readVal prog.tags s0.mem ebBid (Int64.ofNat (4 * j)) (.int .i32) =
            some (.int .i32 (BitVec.ofInt 32 (tk.extraFn (tk.extraBase + j) : Int)))) ∧
      PShape H hm J tk.elems maxCode ∧ Clamped H hm J tk.elems tk.maxLen cl ∧
      Sem.readVal prog.tags s0.mem stBid 5304 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) ∧
      Sem.readVal prog.tags s0.mem stBid 5912 (.int .u64) = some (.int .u64 optLen0) ∧
      Sem.readVal prog.tags s0.mem stBid 5920 (.int .u64) = some (.int .u64 staticLen0) ∧
      (∀ q, hm ≤ q → q < HEAP_SIZE →
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q)))) ∧
      (∀ i ≤ maxCode, freq i < 65536 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq i)))) ∧
      hm + 1 ≤ hVal ∧ hVal ≤ HEAP_SIZE ∧ n = HEAP_SIZE - hVal ∧
      s0.regs = genBitlenRegs stBid ebBid tk maxCode stVal .undef .undef .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (16 : Nat))) .undef .undef (.int .i32 0) ∧
      s1.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal)) r_n .undef r_bits r_xbits r_f
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf)) ∧
      ovf = rs (fun i => if cl (dadP tk.elems (hm + 1 + i)) = tk.maxLen then 1 else 0) (hVal - (hm + 1)) ∧
      BlkMut s0.mem s1.mem stBid (GenBitlenModByte tk maxCode) ∧
      (∀ q, hm ≤ q → q < hVal →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (cl (H q))))) ∧
      (∀ q, hVal ≤ q → q < HEAP_SIZE →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q)))) ∧
      (∀ i ≤ maxCode, (¬ ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 0#16)) ∧
      (∀ i < tk.treeCap, ∃ dl : BitVec 16,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
      (∀ b ≤ 15,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16
            (rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = b then 1 else 0) (hVal - (hm + 1)))))) ∧
      Sem.readVal prog.tags s1.mem stBid 5912 (.int .u64) =
        some (.int .u64 (optLen0 + rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (cl (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal - (hm + 1)))) ∧
      Sem.readVal prog.tags s1.mem stBid 5920 (.int .u64) =
        some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal - (hm + 1)) else 0#64))
  meas := fun s =>
    match s.regs.lookup "h" with
    | some (.int .i32 bv, _) => HEAP_SIZE - bv.toInt.toNat
    | _ => 0 }

def gbLoop2Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 n s1 =>
    ∃ (stBid ebBid : BlockId) (sblk : Block) (tk : TreeKind) (maxCode R M0 : Nat)
      (c0 c : Nat → Nat) (stVal r_n0 r_bits0 r_xbits0 r_f0 r_n r_bits r_xbits r_f : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧ maxCode < tk.elems ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      s0.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0 .undef r_bits0 r_xbits0 r_f0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (2 * M0 : Nat))) ∧
      s1.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n .undef r_bits r_xbits r_f
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (2 * R : Nat))) ∧
      1 ≤ R ∧ R ≤ M0 ∧ M0 ≤ 573 ∧ n = R ∧
      (∀ b ≤ 15, c0 b ≤ tk.elems ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (c0 b)))) ∧
      c = repairIter tk.maxLen (M0 - R) c0 ∧
      kc c tk.maxLen = 2 ^ tk.maxLen + R ∧
      rs c (tk.maxLen + 1) ≤ tk.elems ∧ c 0 = 0 ∧ R + 1 ≤ c tk.maxLen ∧
      (∀ b, tk.maxLen < b → b ≤ 15 → c b = 0) ∧
      BlkMut s0.mem s1.mem stBid (fun i => 2976 ≤ i ∧ i < 3008) ∧
      ∀ b ≤ 15, Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (c b)))
  meas := fun s =>
    match s.regs.lookup "overflow" with
    | some (.int .i32 bv, _) => bv.toInt.toNat / 2
    | _ => 0 }

def gbLoop3Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 n s1 =>
    ∃ (stBid ebBid : BlockId) (sblk : Block) (tk : TreeKind) (maxCode bitsVal ovf : Nat)
      (c : Nat → Nat) (stVal r_n r_xbits r_f : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧ s1.mem = s0.mem ∧ maxCode < tk.elems ∧
      s0.mem.blocks stBid = some sblk ∧ 5968 ≤ sblk.size ∧
      s0.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.maxLen - 1))) r_xbits r_f
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf)) ∧
      s1.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xbits r_f
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf)) ∧
      deepest c (tk.maxLen - 1) ≤ bitsVal ∧ bitsVal ≤ tk.maxLen - 1 ∧
      1 ≤ deepest c (tk.maxLen - 1) ∧ c (deepest c (tk.maxLen - 1)) ≠ 0 ∧
      (∀ j, bitsVal < j → j ≤ tk.maxLen - 1 → c j = 0) ∧
      (∀ b ≤ 15, c b ≤ tk.elems) ∧ n = bitsVal ∧
      ∀ b ≤ 15, Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (c b)))
  meas := fun s =>
    match s.regs.lookup "bits" with
    | some (.int .i32 bv, _) => bv.toInt.toNat
    | _ => 0 }

def gbLoop4Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 n s1 =>
    ∃ (stBid ebBid : BlockId) (sblk : Block) (tk : TreeKind) (hm J maxCode bitsVal hVal : Nat)
      (H freq blFinal len0 lenCur : Nat → Nat) (optBase : BitVec 64)
      (stVal r_n0 r_bits0 r_xbits0 r_f0 r_n r_m r_xbits r_f : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      s0.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0 .undef r_bits0 r_xbits0 r_f0 (.int .i32 0) ∧
      s1.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal)) r_n r_m
        (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xbits r_f (.int .i32 0) ∧
      bitsVal ≤ tk.maxLen ∧ n = bitsVal ∧
      hm + 1 ≤ hVal ∧ hVal ≤ HEAP_SIZE ∧
      PShape H hm J tk.elems maxCode ∧
      Sem.readVal prog.tags s0.mem stBid 5304 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) ∧
      (∀ i ≤ maxCode, len0 i ≤ tk.maxLen ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (len0 i)))) ∧
      Sem.readVal prog.tags s0.mem stBid 5912 (.int .u64) =
        some (.int .u64 (optBase + rs64 (fun i =>
          if 1 ≤ len0 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len0 i + tk.extraFn i) else 0#64)
          (maxCode + 1))) ∧
      nLeavesPrefix H hm maxCode hVal = rs blFinal (bitsVal + 1) ∧
      (∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blFinal b)))) ∧
      (∀ q, hm ≤ q → q < HEAP_SIZE →
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q)))) ∧
      (∀ i ≤ maxCode, freq i < 65536 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq i)))) ∧
      BlkMut s0.mem s1.mem stBid (fun off =>
        (∃ i < tk.treeCap, i ≤ maxCode ∧ tk.treeOff + 4 * i + 2 ≤ off ∧ off < tk.treeOff + 4 * i + 4) ∨
        (5912 ≤ off ∧ off < 5920)) ∧
      (∀ i ≤ maxCode, lenCur i ≤ tk.maxLen ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (lenCur i)))) ∧
      (∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenCur i) ∧
      (∀ i < tk.treeCap, ∃ dl : BitVec 16,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
      (∀ q, hVal ≤ q → q < HEAP_SIZE → H q ≤ maxCode → bitsVal < lenCur (H q)) ∧
      (∀ b, bitsVal < b → b ≤ tk.maxLen →
        rs (fun q => if hVal ≤ q ∧ H q ≤ maxCode ∧ lenCur (H q) = b then 1 else 0) HEAP_SIZE = blFinal b) ∧
      (∀ q1 q2, hVal ≤ q1 → q1 < q2 → q2 < HEAP_SIZE → H q1 ≤ maxCode → H q2 ≤ maxCode →
        lenCur (H q1) ≤ lenCur (H q2)) ∧
      Sem.readVal prog.tags s1.mem stBid 5912 (.int .u64) =
        some (.int .u64 (optBase + rs64 (fun i =>
          if 1 ≤ lenCur i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
          (maxCode + 1)))
  meas := fun s =>
    match s.regs.lookup "bits" with
    | some (.int .i32 bv, _) => bv.toInt.toNat
    | _ => 0 }

def gbLoop5Ann (prog : Prog) : LoopAnn := {
  inv := fun s0 m_meas s1 =>
    ∃ (stBid ebBid : BlockId) (sblk : Block) (tk : TreeKind) (hm J maxCode bitsVal h0 hVal nVal : Nat)
      (H freq blFinal len0 lenCur : Nat → Nat) (optBase : BitVec 64) (stVal r_m0 r_m r_xbits r_f : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      s0.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits h0))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (blFinal bitsVal))) r_m0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xbits r_f (.int .i32 0) ∧
      s1.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits nVal)) r_m
        (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xbits r_f (.int .i32 0) ∧
      1 ≤ bitsVal ∧ bitsVal ≤ tk.maxLen ∧
      hm + 1 ≤ hVal ∧ hVal ≤ HEAP_SIZE ∧ nVal ≤ blFinal bitsVal ∧ m_meas = hVal ∧
      PShape H hm J tk.elems maxCode ∧
      Sem.readVal prog.tags s0.mem stBid 5304 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) ∧
      (∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blFinal b)))) ∧
      (∀ i ≤ maxCode, len0 i ≤ tk.maxLen ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (len0 i)))) ∧
      Sem.readVal prog.tags s0.mem stBid 5912 (.int .u64) =
        some (.int .u64 (optBase + rs64 (fun i =>
          if 1 ≤ len0 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len0 i + tk.extraFn i) else 0#64)
          (maxCode + 1))) ∧
      nLeavesPrefix H hm maxCode hVal = rs blFinal bitsVal + nVal ∧
      (∀ q, hm ≤ q → q < HEAP_SIZE →
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q)))) ∧
      (∀ i ≤ maxCode, freq i < 65536 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq i)))) ∧
      BlkMut s0.mem s1.mem stBid (fun off =>
        (∃ i < tk.treeCap, i ≤ maxCode ∧ tk.treeOff + 4 * i + 2 ≤ off ∧ off < tk.treeOff + 4 * i + 4) ∨
        (5912 ≤ off ∧ off < 5920)) ∧
      (∀ i ≤ maxCode, lenCur i ≤ tk.maxLen ∧
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (lenCur i)))) ∧
      (∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenCur i) ∧
      (∀ i < tk.treeCap, ∃ dl : BitVec 16,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
      (∀ q, hVal ≤ q → q < HEAP_SIZE → H q ≤ maxCode → bitsVal ≤ lenCur (H q)) ∧
      (∀ b, bitsVal < b → b ≤ tk.maxLen →
        rs (fun q => if hVal ≤ q ∧ H q ≤ maxCode ∧ lenCur (H q) = b then 1 else 0) HEAP_SIZE = blFinal b) ∧
      rs (fun q => if hVal ≤ q ∧ H q ≤ maxCode ∧ lenCur (H q) = bitsVal then 1 else 0) HEAP_SIZE =
        blFinal bitsVal - nVal ∧
      (∀ q1 q2, hVal ≤ q1 → q1 < q2 → q2 < HEAP_SIZE → H q1 ≤ maxCode → H q2 ≤ maxCode →
        lenCur (H q1) ≤ lenCur (H q2)) ∧
      Sem.readVal prog.tags s1.mem stBid 5912 (.int .u64) =
        some (.int .u64 (optBase + rs64 (fun i =>
          if 1 ≤ lenCur i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
          (maxCode + 1)))
  meas := fun s =>
    match s.regs.lookup "h" with
    | some (.int .i32 bv, _) => bv.toInt.toNat
    | _ => 0 }

@[simp] theorem intKind_bits_i32 : IntKind.i32.bits = 32 := rfl
@[simp] theorem intKind_signed_i8 : IntKind.i8.signed = true := rfl
@[simp] theorem intKind_signed_u8 : IntKind.u8.signed = false := rfl
@[simp] theorem intKind_signed_i16 : IntKind.i16.signed = true := rfl
@[simp] theorem intKind_signed_u16 : IntKind.u16.signed = false := rfl
@[simp] theorem intKind_signed_i32 : IntKind.i32.signed = true := rfl
@[simp] theorem intKind_signed_u32 : IntKind.u32.signed = false := rfl
@[simp] theorem intKind_signed_i64 : IntKind.i64.signed = true := rfl
@[simp] theorem intKind_signed_u64 : IntKind.u64.signed = false := rfl

theorem bv32_toInt_ofNat {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).toInt = (n : Int) := by
  rw [← BitVec.ofInt_natCast]; exact bv32_ti_ofNat hn

theorem bv32_valIntNum {z : Int} (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    valIntNum .i32 (BitVec.ofInt IntKind.i32.bits z) = z :=
  bv32_ti_ofInt h1 h2

theorem bv32_idx {z : Int} (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    (if IntKind.i32.signed then (BitVec.ofInt IntKind.i32.bits z).toInt
     else ((BitVec.ofInt IntKind.i32.bits z).toNat : Int)) = z :=
  bv32_ti_ofInt h1 h2

theorem bv32_cast_eq {z : Int} (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    Val.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits z))) =
      Val.int .i32 (BitVec.ofInt IntKind.i32.bits z) :=
  congrArg (fun x => Val.int .i32 (BitVec.ofInt IntKind.i32.bits x)) (bv32_valIntNum h1 h2)

theorem bv32_toNat_ofInt {n : Nat} (hn : n < 2147483648) :
    (BitVec.ofInt IntKind.i32.bits (n : Int)).toInt.toNat = n := by
  rw [bv32_ti_ofNat hn]; exact Int.toNat_natCast n

theorem u16_to_u32_valIntNum {n : Nat} (hn : n < 65536) :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u16 (BitVec.ofNat 16 n))) = (n : Int) := by
  unfold valIntNum
  simp only [intKind_signed_u32, intKind_signed_u16, Bool.false_eq_true, ↓reduceIte]
  change ((BitVec.ofInt 32 ↑(BitVec.ofNat 16 n).toNat).toNat : Int) = (n : Int)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem i32_to_u32_valIntNum {n : Nat} (hn : n < 2 ^ 31) :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (n : Int)))) = (n : Int) := by
  rw [bv32_valIntNum (by omega) (by omega)]
  unfold valIntNum
  simp only [intKind_signed_u32, Bool.false_eq_true, ↓reduceIte]
  change ((BitVec.ofInt 32 (n : Int)).toNat : Int) = (n : Int)
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem i32_to_u64_bv {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.ofInt 64 (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (n : Int))))) =
      BitVec.ofNat 64 n := by
  rw [bv32_valIntNum (by omega) (by omega)]
  unfold valIntNum
  simp only [intKind_signed_u64, Bool.false_eq_true, ↓reduceIte]
  change BitVec.ofInt 64 ↑(BitVec.ofInt 64 (n : Int)).toNat = BitVec.ofNat 64 n
  rw [bv64_ofInt_natCast, bv64_ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem u32_of_i32_to_u64_bv {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.ofInt 64 (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (n : Int))))) =
      BitVec.ofNat 64 n := by
  rw [i32_to_u32_valIntNum hn, bv64_ofInt_natCast]

@[simp] theorem genBitlenRegs_lookup_ovf (st eb : BlockId) (tk : TreeKind) (mc : Nat)
    (sv rh rn rm rb rx rf ro : Val) :
    (genBitlenRegs st eb tk mc sv rh rn rm rb rx rf ro).lookup "overflow" = some (ro, .int .i32) := rfl

@[simp] theorem genBitlenRegs_lookup_bits (st eb : BlockId) (tk : TreeKind) (mc : Nat)
    (sv rh rn rm rb rx rf ro : Val) :
    (genBitlenRegs st eb tk mc sv rh rn rm rb rx rf ro).lookup "bits" = some (rb, .int .i32) := rfl

@[simp] theorem genBitlenRegs_lookup_h (st eb : BlockId) (tk : TreeKind) (mc : Nat)
    (sv rh rn rm rb rx rf ro : Val) :
    (genBitlenRegs st eb tk mc sv rh rn rm rb rx rf ro).lookup "h" = some (rh, .int .i32) := rfl

@[simp] theorem gbLoop0Ann_meas (prog : Prog) (s : SymState) :
    (gbLoop0Ann prog).meas s = match s.regs.lookup "bits" with
      | some (.int .i32 bv, _) => 16 - bv.toInt.toNat | _ => 0 := rfl

@[simp] theorem gbLoop1Ann_meas (prog : Prog) (s : SymState) :
    (gbLoop1Ann prog).meas s = match s.regs.lookup "h" with
      | some (.int .i32 bv, _) => HEAP_SIZE - bv.toInt.toNat | _ => 0 := rfl

@[simp] theorem gbLoop2Ann_meas (prog : Prog) (s : SymState) :
    (gbLoop2Ann prog).meas s = match s.regs.lookup "overflow" with
      | some (.int .i32 bv, _) => bv.toInt.toNat / 2 | _ => 0 := rfl

@[simp] theorem gbLoop3Ann_meas (prog : Prog) (s : SymState) :
    (gbLoop3Ann prog).meas s = match s.regs.lookup "bits" with
      | some (.int .i32 bv, _) => bv.toInt.toNat | _ => 0 := rfl

@[simp] theorem gbLoop4Ann_meas (prog : Prog) (s : SymState) :
    (gbLoop4Ann prog).meas s = match s.regs.lookup "bits" with
      | some (.int .i32 bv, _) => bv.toInt.toNat | _ => 0 := rfl

@[simp] theorem gbLoop5Ann_meas (prog : Prog) (s : SymState) :
    (gbLoop5Ann prog).meas s = match s.regs.lookup "h" with
      | some (.int .i32 bv, _) => bv.toInt.toNat | _ => 0 := rfl

def annStmtAt (ss : List AnnStmt) : Nat → AnnStmt
  | 0 => match ss with | s :: _ => s | [] => .nop
  | k + 1 => match ss with | _ :: rest => annStmtAt rest k | [] => .nop

def loopAt6 (a0 a1 a2 a3 a4 a5 : LoopAnn) : Nat → Option LoopAnn
  | 0 => some a0
  | n + 1 => match n with
    | 0 => some a1
    | n + 1 => match n with
      | 0 => some a2
      | n + 1 => match n with
        | 0 => some a3
        | n + 1 => match n with
          | 0 => some a4
          | n + 1 => match n with
            | 0 => some a5
            | _ + 1 => none

def genBitlenAnn (prog : Prog) : AnnStmt :=
  annotateCStmt {
    stkVars := []
    loops := loopAt6 (gbLoop0Ann prog) (gbLoop1Ann prog) (gbLoop2Ann prog)
      (gbLoop3Ann prog) (gbLoop4Ann prog) (gbLoop5Ann prog)
  } treesTU_fn_gen_bitlen.body

theorem genBitlenAnn_erase (prog : Prog) :
    (genBitlenAnn prog).erase = treesTU_fn_gen_bitlen.body :=
  erase_annotateCStmt _ _

end Zlib.Proof.TreesBitlenSetup
