import Zlib.Proof.Gzread.Look.VC.VC11

/-! # `gz_look`, `size = 0`: the allocation segment with its intermediate facts derived
(`Zlib.Proof.GzreadLookAllocC`)

`GzLookAfterAlloc` is the state predicate after `state->in = malloc(want); state->out = malloc(want << 1);`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `rv` is `NULL` or a fresh read-write heap block of `n` bytes in `m'`, absent in `m`. -/
def GzFreshHeap (m m' : Mem) (rv : Val) (n : Nat) : Prop :=
  rv = .null ∨ ∃ b blk, rv = .ptr b 0 ∧ m.blocks b = none ∧ m'.blocks b = some blk ∧
    blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = n

/-- State after the two allocations and the two pointer stores of `gz_look`. -/
def GzLookAfterAlloc (tags : TypeEnv) (m : Mem) (os : OSState) (gz : BlockId) (vals : FieldVals) (w : BitVec 32)
    (rv1 rv2 : Val) (m4 : Mem) (os4 : OSState) : Prop :=
  os4 = os ∧ m.nextBlock ≤ m4.nextBlock ∧
  StructAt tags m4 gz 0 gzStateSchema true ((vals.set "in" rv1).set "out" rv2) ∧
  (∀ b, b ≠ gz → (m.blocks b).isSome = true → m4.blocks b = m.blocks b) ∧
  GzFreshHeap m m4 rv1 w.toNat ∧ GzFreshHeap m m4 rv2 (w <<< (1 : Nat)).toNat ∧
  (∀ b1 b2, rv1 = .ptr b1 0 → rv2 = .ptr b2 0 → b1 ≠ b2) ∧
  (∀ b, m.blocks b = none → (m4.blocks b).isSome = true → rv1 = .ptr b 0 ∨ rv2 = .ptr b 0) ∧
  (∀ blk, m.blocks gz = some blk → ∃ blk', m4.blocks gz = some blk' ∧ BlockMetaEq blk blk' ∧
    ∀ i, (i < 48 ∨ 64 ≤ i) → blk'.bytes i = blk.bytes i) ∧
  (∀ b, m.blocks b = none → (m4.blocks b).isSome = true → m.nextBlock ≤ b)

theorem gzr_malloc_ge {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {b : BlockId}
    (h : MallocPost m os args rv m' os') (hr : rv = .ptr b 0) : m.nextBlock ≤ b := by
  rcases h with ⟨_, _, ⟨hrv, _⟩ | ⟨_, bid, _, _, hrv, _, hge, _⟩⟩
  · rw [hr] at hrv; cases hrv
  · rw [hr] at hrv; cases hrv; exact hge

theorem gzL_mallocPost {m m' : Mem} {os os' : OSState} {n : BitVec 64} {rv : Val} {gz : BlockId}
    (hpo : MallocPost m os [.int .u64 n] rv m' os') (hgz : (m.blocks gz).isSome = true) :
    os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧
    (∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b) ∧
    ((rv = .null ∧ ∀ b, m'.blocks b = m.blocks b) ∨
      ∃ b blk, rv = .ptr b 0 ∧ m.blocks b = none ∧ m'.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
        blk.size = n.toNat ∧ ∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
    m'.blocks gz = m.blocks gz := by
  rcases hpo with ⟨hos, hle, ⟨hrv, hbl⟩ | ⟨n', bid, blk, hargs, hrv, _, _, _, hnone, hbid, hsz, _, hp, hk, _, hne⟩⟩
  · exact ⟨hos, hle, fun b _ => hbl b, Or.inl ⟨hrv, hbl⟩, hbl gz⟩
  · simp only [List.cons.injEq, and_true] at hargs
    have hne' : ∀ b, (m.blocks b).isSome = true → b ≠ bid := fun b hb he => by
      subst he; rw [hnone] at hb; cases hb
    refine ⟨hos, hle, fun b hb => hne b (hne' b hb), Or.inr ⟨bid, blk, hrv, hnone, hbid, hk, hp, ?_, hne⟩,
      hne gz (hne' gz hgz)⟩
    cases hargs; exact hsz

theorem gzL_vst_ptr_u8 {rv : Val} (h : rv = .null ∨ ∃ b, rv = .ptr b 0) :
    ValScalarTyped ((CTy.int IntKind.u8).ptr) rv := by
  rcases h with rfl | ⟨b, rfl⟩ <;> simp [ValScalarTyped, CTy.unqual]

theorem gzLook_allocSeg_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {J1 : SymState → Prop}
    {m : Mem} {os : OSState} {gz : BlockId} {vals : FieldVals} {w : BitVec 32}
    (hc : contracts "malloc" = some c) (hsym : c.sym = "malloc") (hret : c.retTy = .ptr .void)
    (hpt : c.paramTys = [.int .u64]) (hva : c.variadic = false)
    (hpre_c : ∀ m os' n, os' = os → c.pre m os' [.int .u64 n]) (hpost_c : c.post = MallocPost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvw : vals "want" = some (.int .u32 w))
    (HT : ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz vals w rv1 rv2 m4 os4 → (rv1 = .null ∨ rv2 = .null) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLookBlkK K with normal := J1 }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m4, os := os4 } gzLookAllocFail)
    (HJ : ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz vals w rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      J1 { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m4, os := os4 }) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLookBlkK K with normal := J1 }
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookAllocList := by
  obtain ⟨gblk, hgb⟩ := hsat.blk_some
  have hgzs : (m.blocks gz).isSome = true := by simp [hgb]
  refine gzLook_allocSeg h hc hsym hret hpt hva hpre_c hpost_c hsat hvw (fun rv m' os' hpo => ?_)
    (fun rv1 m1 os1 m2 hpo1 hw1 => ?_)
  · obtain ⟨_, _, _, _, hgz1⟩ := gzL_mallocPost hpo hgzs
    obtain ⟨m'', hw, _, _⟩ := (hsat.of_blocks_eq hgz1).writeField_some
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) (by decide) (gzL_vst_ptr_u8 (mallocPost_rv hpo))
    exact ⟨gblk, hgz1.trans hgb, m'', hw⟩
  obtain ⟨hos1, hle1, hold1, hcase1, hgz1⟩ := gzL_mallocPost hpo1 hgzs
  obtain ⟨m2', hw1', hs2, hmut2⟩ := (hsat.of_blocks_eq hgz1).writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) (by decide) (gzL_vst_ptr_u8 (mallocPost_rv hpo1))
  have e2 : m2 = m2' := Option.some.inj (hw1.symm.trans hw1')
  subst e2
  obtain ⟨g2, hg2⟩ := hs2.blk_some
  have hgz2s : (m2.blocks gz).isSome = true := by simp [hg2]
  refine ⟨_, hs2, (FieldVals.set_ne _ _ (by decide)).trans hvw, fun rv m' os' hpo => ?_,
    fun rv2 m3 os3 m4 hpo2 hw2 => ?_⟩
  · obtain ⟨_, _, _, _, hgz3⟩ := gzL_mallocPost hpo hgz2s
    obtain ⟨m'', hw, _, _⟩ := (hs2.of_blocks_eq hgz3).writeField_some
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) (by decide) (gzL_vst_ptr_u8 (mallocPost_rv hpo))
    exact ⟨g2, hgz3.trans hg2, m'', hw⟩
  obtain ⟨hos3, hle3, hold3, hcase2, hgz3⟩ := gzL_mallocPost hpo2 hgz2s
  obtain ⟨m4', hw2', hs4, hmut4⟩ := (hs2.of_blocks_eq hgz3).writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) (by decide) (gzL_vst_ptr_u8 (mallocPost_rv hpo2))
  have e4 : m4 = m4' := Option.some.inj (hw2.symm.trans hw2')
  subst e4
  have hgzne : ∀ b, m.blocks b = none → b ≠ gz := fun b hb he => by subst he; rw [hgb] at hb; cases hb
  have k12 : ∀ b, b ≠ gz → m2.blocks b = m1.blocks b := fun b hb => writeVal_blocks_ne hw1 hb
  have k34 : ∀ b, b ≠ gz → m4.blocks b = m3.blocks b := fun b hb => writeVal_blocks_ne hw2 hb
  have hA : GzLookAfterAlloc prog.tags m os gz vals w rv1 rv2 m4 os3 := by
    refine ⟨hos3.trans hos1, ?_, hs4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.le_trans hle1 (Nat.le_trans hmut2.1 (Nat.le_trans hle3 hmut4.1))
    · intro b hb hs
      have e1 : m1.blocks b = m.blocks b := hold1 b hs
      have e2 : m2.blocks b = m.blocks b := (k12 b hb).trans e1
      have e3 : m3.blocks b = m2.blocks b := hold3 b (by rw [e2]; exact hs)
      rw [k34 b hb, e3, e2]
    · rcases hcase1 with ⟨hr, _⟩ | ⟨b1, blk1, hr, hn1, hb1, hk1, hp1, hsz1, _⟩
      · exact Or.inl hr
      · have hb1g := hgzne b1 hn1
        have e2 : m2.blocks b1 = some blk1 := (k12 b1 hb1g).trans hb1
        have e3 : m3.blocks b1 = some blk1 := (hold3 b1 (by simp [e2])).trans e2
        exact Or.inr ⟨b1, blk1, hr, hn1, (k34 b1 hb1g).trans e3, hk1, hp1, by rw [hsz1, bv64_ofInt_u32_toNat]⟩
    · rcases hcase2 with ⟨hr, _⟩ | ⟨b2, blk2, hr, hn2, hb2, hk2, hp2, hsz2, _⟩
      · exact Or.inl hr
      · have hb2g : b2 ≠ gz := fun he => by subst he; rw [hg2] at hn2; cases hn2
        have hm2 : m.blocks b2 = none := by
          cases hmb : m.blocks b2 with
          | none => rfl
          | some blk =>
            have := (k12 b2 hb2g).trans (hold1 b2 (by simp [hmb]))
            rw [hmb, hn2] at this; cases this
        exact Or.inr ⟨b2, blk2, hr, hm2, (k34 b2 hb2g).trans hb2, hk2, hp2, by rw [hsz2, bv64_ofInt_u32_toNat]⟩
    · intro b1 b2 h1 h2 he
      subst he
      rcases hcase1 with ⟨hr, _⟩ | ⟨b1', blk1, hr, hn1, hb1, _⟩
      · rw [hr] at h1; cases h1
      · rw [hr] at h1; cases h1
        rcases hcase2 with ⟨hr2, _⟩ | ⟨b2', blk2, hr2, hn2, _⟩
        · rw [hr2] at h2; cases h2
        · rw [hr2] at h2; cases h2
          rw [k12 _ (hgzne _ hn1), hb1] at hn2; cases hn2
    · intro b hn hs4
      have hbg := hgzne b hn
      rw [k34 b hbg] at hs4
      rcases hcase2 with ⟨_, hbl⟩ | ⟨b2, _, hr2, _, _, _, _, _, hne2⟩
      · rw [hbl, k12 b hbg] at hs4
        rcases hcase1 with ⟨_, hbl1⟩ | ⟨b1, _, hr1, _, _, _, _, _, hne1⟩
        · rw [hbl1, hn] at hs4; cases hs4
        · by_cases hb1 : b = b1
          · subst hb1; exact Or.inl hr1
          · rw [hne1 b hb1, hn] at hs4; cases hs4
      · by_cases hb2 : b = b2
        · subst hb2; exact Or.inr hr2
        · rw [hne2 b hb2, k12 b hbg] at hs4
          rcases hcase1 with ⟨_, hbl1⟩ | ⟨b1, _, hr1, _, _, _, _, _, hne1⟩
          · rw [hbl1, hn] at hs4; cases hs4
          · by_cases hb1 : b = b1
            · subst hb1; exact Or.inl hr1
            · rw [hne1 b hb1, hn] at hs4; cases hs4
    · intro blk hb
      rw [← hgz1] at hb
      obtain ⟨blk2, hb2, hm2, hy2⟩ := hmut2.2.2 blk hb
      rw [← hgz3] at hb2
      obtain ⟨blk4, hb4, hm4, hy4⟩ := hmut4.2.2 blk2 hb2
      refine ⟨blk4, hb4, ⟨hm4.1.trans hm2.1, hm4.2.1.trans hm2.2.1, hm4.2.2.1.trans hm2.2.2.1,
        hm4.2.2.2.1.trans hm2.2.2.2.1, hm4.2.2.2.2.trans hm2.2.2.2.2⟩, fun i hi => ?_⟩
      have h48 : (0 : Int64).toInt.toNat = 0 := rfl
      rw [hy4 i (by rw [h48]; dsimp only; omega), hy2 i (by rw [h48]; dsimp only; omega)]
    · intro b hn hs4
      have hbg := hgzne b hn
      rw [k34 b hbg] at hs4
      rcases hcase2 with ⟨_, hbl⟩ | ⟨b2, _, hr2, _, _, _, _, _, hne2⟩
      · rw [hbl, k12 b hbg] at hs4
        rcases hcase1 with ⟨_, hbl1⟩ | ⟨b1, _, hr1, _, _, _, _, _, hne1⟩
        · rw [hbl1, hn] at hs4; cases hs4
        · by_cases hb1 : b = b1
          · subst hb1; exact gzr_malloc_ge hpo1 hr1
          · rw [hne1 b hb1, hn] at hs4; cases hs4
      · by_cases hb2 : b = b2
        · subst hb2; exact Nat.le_trans (Nat.le_trans hle1 hmut2.1) (gzr_malloc_ge hpo2 hr2)
        · rw [hne2 b hb2, k12 b hbg] at hs4
          rcases hcase1 with ⟨_, hbl1⟩ | ⟨b1, _, hr1, _, _, _, _, _, hne1⟩
          · rw [hbl1, hn] at hs4; cases hs4
          · by_cases hb1 : b = b1
            · subst hb1; exact gzr_malloc_ge hpo1 hr1
            · rw [hne1 b hb1, hn] at hs4; cases hs4
  refine ⟨_, hs4, by simp [FieldVals.set], by simp [FieldVals.set], fun hn => HT rv1 rv2 m4 os3 hA hn,
    fun h1 h2 => HJ rv1 rv2 m4 os3 hA h1 h2⟩

end Zlib.Proof
