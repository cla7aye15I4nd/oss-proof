import Zlib.Proof.Core.AutoHelpers
import Zlib.Code.«compress.c»

/-!
# Safety & Bounded-Termination Proofs for `compress.c` (`compress2_z`, `compress2`, `compress_z`, `compress`)

Proves all 4 remaining public API safety & bounded-termination contracts of `compress.c`
(`compress2_z_contract`, `compress2_contract`, `compress_z_contract`, `compress_contract`)
modularly over `FrozenDeflateExportSpecs` using functional VCGen (`vcFn`,
`FrozenCallSpec.of_vcFn_local`, `vcCallSpec_to_ContractSafe`) and `LocalEffect`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

/-! ## 1. Common Types, Memory, and Framing Helpers -/

private abbrev bytefCTy : CTy := .typedef "Bytef" (.typedef "Byte" (.int .u8))
private abbrev zSizeTCTy : CTy := .typedef "z_size_t" (.int .u64)
private abbrev uLongCTy : CTy := .typedef "uLong" (.int .u64)
private abbrev uLongfCTy : CTy := .typedef "uLongf" (.typedef "uLong" (.int .u64))
private abbrev uIntCTy : CTy := .typedef "uInt" (.int .u32)
private abbrev zStreamCTy : CTy := .typedef "z_stream" (.structTy "z_stream_s")

private theorem sizeofTy_zStreamCTy (tags : TypeEnv)
    (ht : tags = (progOfTUs Zlib.allFiles).tags) :
    sizeofTy tags zStreamCTy = 112 := by
  subst ht
  rw [← sizeofTy_unqual]
  exact sizeofTy_z_stream_s

private theorem alignofTy_zStreamCTy (tags : TypeEnv)
    (ht : tags = (progOfTUs Zlib.allFiles).tags) :
    alignofTy tags zStreamCTy = 8 := by
  subst ht
  rw [← alignofTy_unqual]
  exact alignofTy_z_stream_s

private theorem sizeofTy_u64_alias (tags : TypeEnv) (ty : CTy) (hu : ty.unqual = .int .u64) :
    sizeofTy tags ty = 8 := by
  rw [← sizeofTy_unqual, hu, sizeofTy_int]; rfl

private theorem alignofTy_u64_alias (tags : TypeEnv) (ty : CTy) (hu : ty.unqual = .int .u64) :
    alignofTy tags ty = 8 := by
  rw [← alignofTy_unqual, hu, alignofTy_int]; rfl

private theorem sizeofTy_bytefCTy (tags : TypeEnv) :
    sizeofTy tags bytefCTy = 1 := by
  rw [← sizeofTy_unqual]
  change sizeofTy tags (.int .u8) = 1
  rw [sizeofTy_int]; rfl

private theorem enumConst_prog_none {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (name : String) (hnm : name ∉ allEnumConstNames) :
    Sem.enumConst? prog.tags name = none := by
  rw [h.base.prog_tags_eq]
  exact enumConst_none_of_not_mem hnm

private theorem baseEnv_lookup_none {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {fnName sym : String}
    (hstat : prog.fnStatics fnName = [])
    (hnsym : sym ∉ allGlobalVarNames) :
    (prog.fnStatics fnName ++ prog.globalEnv).lookup sym = none := by
  rw [hstat, List.nil_append, h.base.globalEnv_eq]
  exact h.base.gEnv_lookup_none sym hnsym

private theorem m0_fresh_of_ge_nextBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    {bid : BlockId} (hle : m.nextBlock ≤ bid) :
    (m0.blocks bid).isNone = true ∧ bid ≠ os0.errnoBlk := by
  have hne : bid ≠ os0.errnoBlk := by
    intro heq
    subst heq
    obtain ⟨eblk, heblk, _⟩ := hlib.2.2.errnoValid
    rw [hlib.2.2.errnoBlkEq] at heblk
    exact Nat.not_lt_of_ge hle (lt_nextBlock_of_some heblk)
  have hnone : (m0.blocks bid).isNone = true := by
    cases hm0 : m0.blocks bid with
    | none => rfl
    | some _ =>
      exfalso
      have heq := hlib.2.2.roGlobals bid (by simp [hm0]) hne
      rw [m.fresh bid hle, hm0] at heq
      cases heq
  exact ⟨hnone, hne⟩

private theorem libGlobalsOk_of_blocks_eq {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m2 : Mem} {os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hblks : ∀ b, m2.blocks b = m1.blocks b) :
    LibGlobalsOk prog gEnv m0 os0 m2 os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hsz, hal, hp, hk⟩ := hbase.errnoValid
  exact ⟨hall, hnon,
    fun b hb hne => (hblks b).trans (hbase.roGlobals b hb hne),
    hbase.errnoBlkEq,
    ⟨eblk, (hblks os.errnoBlk).trans heblk, hsz, hal, hp, hk⟩,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩

private theorem libGlobalsOk_of_allocAt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {sz al : Nat} {perm : Perm} {kind : AllocKind} {base : UInt64} {init : Nat → MemByte}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) :
    LibGlobalsOk prog gEnv m0 os0
      (allocAt m bid hle sz al perm kind base init hsz hal hba) os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hesz, heal, hep, hek⟩ := hbase.errnoValid
  have hne_err : os.errnoBlk ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some heblk) hle)
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  · intro b hm0b hne
    have hm := hbase.roGlobals b hm0b hne
    have hms : (m.blocks b).isSome = true := by rw [hm]; exact hm0b
    rcases Option.isSome_iff_exists.mp hms with ⟨blk, hmb⟩
    have hnb : b ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hmb) hle)
    rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hnb, hm]
  · exact ⟨eblk, by rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne_err]; exact heblk,
      hesz, heal, hep, hek⟩

private theorem libGlobalsOk_of_freeStack_fresh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {bid : BlockId}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hm0 : (m0.blocks bid).isNone = true) (hne_err : bid ≠ os0.errnoBlk) :
    LibGlobalsOk prog gEnv m0 os0 (m.freeStack [bid]) os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hesz, heal, hep, hek⟩ := hbase.errnoValid
  have hnot_err : os.errnoBlk ∉ ([bid] : List BlockId) := by
    simp [hbase.errnoBlkEq, Ne.symm hne_err]
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  · intro b hm0b hne
    have hnot : b ∉ ([bid] : List BlockId) := by
      simp only [List.mem_singleton]
      intro heq; subst heq
      cases h : m0.blocks b <;> simp [h] at hm0 hm0b
    rw [freeStack_blocks_not_mem m [bid] hnot]
    exact hbase.roGlobals b hm0b hne
  · exact ⟨eblk, by rw [freeStack_blocks_not_mem m [bid] hnot_err]; exact heblk,
      hesz, heal, hep, hek⟩

private theorem libGlobalsOk_of_memMutRange {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hmut : MemMutRange m m' b lo hi)
    (hm0 : (m0.blocks b).isNone = true) (hne_err : b ≠ os0.errnoBlk) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hesz, heal, hep, hek⟩ := hbase.errnoValid
  have hne_e : os.errnoBlk ≠ b := by rw [hbase.errnoBlkEq]; exact Ne.symm hne_err
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  · intro x hm0x hne
    have hnx : x ≠ b := by
      intro heq; subst heq
      cases h : m0.blocks x <;> simp [h] at hm0 hm0x
    rw [hmut.2.1 x hnx]
    exact hbase.roGlobals x hm0x hne
  · exact ⟨eblk, by rw [hmut.2.1 os.errnoBlk hne_e]; exact heblk, hesz, heal, hep, hek⟩

private theorem freeStack_singleton_mem (m : Mem) (bid : BlockId)
    (hk : ∀ blk, m.blocks bid = some blk → blk.kind = .stack) :
    (m.freeStack [bid]).blocks bid = none := by
  unfold Mem.freeStack
  cases hb : m.blocks bid with
  | none => simp [hb]
  | some blk => simp [hb, hk blk hb]

private theorem readU64?_congr_block {m1 m2 : Mem} {b : BlockId} {off : Int64}
    (heq : m2.blocks b = m1.blocks b) :
    readU64? m2 (.ptr b off) = readU64? m1 (.ptr b off) := by
  dsimp only [readU64?]
  rw [readVal_eq_of_blocks_eq [] heq]

private theorem readVal_u64_unqual (tags1 tags2 : TypeEnv) {m : Mem} {b : BlockId} {off : Int64}
    {ty1 ty2 : CTy} (hu1 : ty1.unqual = .int .u64) (hu2 : ty2.unqual = .int .u64) :
    Sem.readVal tags1 m b off ty1 = Sem.readVal tags2 m b off ty2 := by
  unfold Sem.readVal
  simp only [hu1, hu2]

private theorem readU64?_to_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {n : Nat}
    (hu : ty.unqual = .int .u64)
    (h : readU64? m (.ptr b off) = some n) :
    ∃ bv : BitVec 64, Sem.readVal tags m b off ty = some (.int .u64 bv) ∧ bv.toNat = n := by
  dsimp only [readU64?, bind, Option.bind] at h
  cases hr : Sem.readVal [] m b off (.int .u64) with
  | none => simp [hr] at h
  | some v =>
    rw [hr] at h
    cases v with
    | «int» k bv =>
      cases k <;> simp at h
      subst h
      refine ⟨bv, ?_, rfl⟩
      rw [readVal_u64_unqual tags [] (ty2 := .int .u64) hu rfl]
      exact hr
    | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => simp at h

private theorem readVal_u64_to_readU64? {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {bv : BitVec 64}
    (hu : ty.unqual = .int .u64)
    (h : Sem.readVal tags m b off ty = some (.int .u64 bv)) :
    readU64? m (.ptr b off) = some bv.toNat := by
  dsimp only [readU64?, bind, Option.bind]
  rw [readVal_u64_unqual [] tags (ty1 := .int .u64) rfl hu, h]
  rfl

private theorem writeVal_u64_of_typedCell {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {bv : BitVec 64}
    (hu : ty.unqual = .int .u64) (hnc : ty.isConst = false)
    (htc : TypedCell tags m (.ptr b off) (.int .u64)) :
    ∃ m', Sem.writeVal m b off ty (.int .u64 bv) = some m' ∧
      Sem.readVal tags m' b off ty = some (.int .u64 bv) ∧
      TypedCell tags m' (.ptr b off) (.int .u64) ∧
      MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 8) := by
  rcases htc with ⟨b', off', blk, hptr, hb, hp, hin, hal⟩
  cases hptr
  have hsz_ty : sizeofTy tags ty = 8 := sizeofTy_u64_alias tags ty hu
  have hal_ty : alignofTy tags ty = 8 := alignofTy_u64_alias tags ty hu
  have hsz_u64 : sizeofTy tags (.int .u64) = 8 := sizeofTy_u64_alias tags (.int .u64) rfl
  have hal_u64 : alignofTy tags (.int .u64) = 8 := alignofTy_u64_alias tags (.int .u64) rfl
  have hin_ty : Mem.inBounds blk off (sizeofTy tags ty) = true := by
    rw [hsz_ty]; rwa [hsz_u64] at hin
  have hal_ty' : Mem.isAligned blk off (alignofTy tags ty) = true := by
    rw [hal_ty]; rwa [hal_u64] at hal
  have hvt : ValScalarTyped ty (.int .u64 bv) := by
    unfold ValScalarTyped; rw [hu]; exact ⟨bv, rfl⟩
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some hnc hb hp hin_ty hal_ty' hvt
  have hblk' := writeBytes_blocks_eq hb hwb
  have hin_nat := inBounds_iff.mp hin
  have hoff : off.toInt = (off.toInt.toNat : Int) := by omega
  have hmut : MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 8) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) hoff (Nat.le_refl _)
      (by rw [hbs_len, hsz_ty]; exact Nat.le_refl _)
      (fun blk0 hb0 => by
        rw [hb, Option.some.injEq] at hb0; subst blk0
        exact ⟨_, hblk', ⟨BlockMetaEq.refl blk, fun _ => rfl⟩⟩)
  refine ⟨m', hwr, hrd, ⟨b, off, _, rfl, hblk', hp, ?_, ?_⟩, hmut⟩
  · simpa [Mem.inBounds] using hin
  · simpa [Mem.isAligned] using hal

/-- Drop a single freshly-allocated stack block `bid` (allocated at `m_entry.nextBlock ≤ bid`,
mutated inside `m_stk → m_end`, and freed via `m_end.freeStack [bid]`) from a pure-OS
`LocalEffect` with no surviving heap allocations or frees. -/
private theorem localEffect_drop_fresh_stack_block {m_entry m_stk m_end : Mem} {os os' : OSState}
    {bid : BlockId} {P : BlockId → Prop}
    (hle : m_entry.nextBlock ≤ bid)
    (hnext : m_stk.nextBlock = bid + 1)
    (hagree : ∀ b, b ≠ bid → m_stk.blocks b = m_entry.blocks b)
    (hstk_bid : ∃ blk, m_stk.blocks bid = some blk ∧ blk.kind = .stack)
    (heff : LocalEffect m_stk m_end os os' [] (fun b => b = bid ∨ P b) (fun _ => False) (fun _ => False)) :
    LocalEffect m_entry (m_end.freeStack [bid]) os os' [] P (fun _ => False) (fun _ => False) := by
  rcases heff with ⟨hn, hos, hpres, hmut, _, hall⟩
  have hnext_fin : (m_end.freeStack [bid]).nextBlock = m_end.nextBlock := freeStack_nextBlock m_end [bid]
  have hn_le : m_entry.nextBlock ≤ m_end.nextBlock :=
    Nat.le_trans hle (Nat.le_trans (by rw [hnext]; exact Nat.le_succ bid) hn)
  refine ⟨by rw [hnext_fin]; exact hn_le, hos, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
  · intro b hs _ hnp _
    rcases Option.isSome_iff_exists.mp hs with ⟨blk, hb⟩
    have hne : b ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb) hle)
    have hnot : b ∉ ([bid] : List BlockId) := by simp [hne]
    rw [freeStack_blocks_not_mem m_end [bid] hnot]
    have hstkb : m_stk.blocks b = some blk := (hagree b hne).trans hb
    rw [hpres b (by simp [hstkb]) (touchesBlock_nil b) (by rintro (h | h); exact hne h; exact hnp h) id,
      hstkb, hb]
  · intro b blk hb htm _
    have hp : P b := by
      rcases htm with ht | hp
      · exact False.elim (touchesBlock_nil b ht)
      · exact hp
    have hne : b ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb) hle)
    have hnot : b ∉ ([bid] : List BlockId) := by simp [hne]
    have hstkb : m_stk.blocks b = some blk := (hagree b hne).trans hb
    obtain ⟨blk', hb', hmeta, _⟩ := hmut b blk hstkb (Or.inr (Or.inr hp)) id
    refine ⟨blk', by rw [freeStack_blocks_not_mem m_end [bid] hnot]; exact hb', hmeta, fun hnp => False.elim (hnp hp)⟩
  · intro b blk hnone hsome
    have hne : b ≠ bid := by
      intro heq; subst heq
      rcases hstk_bid with ⟨blk0, hb0, hk0⟩
      obtain ⟨blk1, hb1, hmeta1, _⟩ := hmut b blk0 hb0 (Or.inr (Or.inl rfl)) id
      have hfree := freeStack_singleton_mem m_end b (fun blk2 hb2 => by
        rw [hb1, Option.some.injEq] at hb2; subst hb2; exact hmeta1.2.2.2.1.trans hk0)
      rw [hfree] at hsome
      cases hsome
    have hnot : b ∉ ([bid] : List BlockId) := by simp [hne]
    rw [freeStack_blocks_not_mem m_end [bid] hnot] at hsome
    have hstk_none : m_stk.blocks b = none := (hagree b hne).trans hnone
    obtain ⟨hge, hlt, hkind⟩ := hall b blk hstk_none hsome
    exact ⟨Nat.le_trans hle (Nat.le_trans (by rw [hnext]; exact Nat.le_succ bid) hge),
      by rw [hnext_fin]; exact hlt, hkind⟩

/-- Collapse a `LocalEffect` with explicit mut-ranges into a pure `mb`-only `LocalEffect`. -/
private theorem localEffect_to_mb_only {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb mb' a a' f : BlockId → Prop}
    (h : LocalEffect m m' os os' mr mb a f)
    (hcov : ∀ b, (TouchesBlock mr b ∨ mb b) → mb' b)
    (ha : ∀ b, a b → a' b) :
    LocalEffect m m' os os' [] mb' a' f := by
  rcases h with ⟨hnext, hos, hpres, hmut, hfr, hall⟩
  refine ⟨hnext, hos, ?_, ?_, hfr, ?_⟩
  · intro b hs _ hnm' hnf
    exact hpres b hs (fun ht => hnm' (hcov b (Or.inl ht))) (fun hm => hnm' (hcov b (Or.inr hm))) hnf
  · intro b blk hb htm' hnf
    have hmb' : mb' b := by
      rcases htm' with ht | hm
      · exact False.elim (touchesBlock_nil b ht)
      · exact hm
    by_cases htm : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, _⟩ := hmut b blk hb htm hnf
      exact ⟨blk', hb', hmeta, fun hnm' => False.elim (hnm' hmb')⟩
    · have hnot := not_or.mp htm
      have heq := hpres b (by simp [hb]) hnot.1 hnot.2 hnf
      exact ⟨blk, heq.trans hb, BlockMetaEq.refl blk, fun hnm' => False.elim (hnm' hmb')⟩
  · intro b blk hn hs
    obtain ⟨h1, h2, hk⟩ := hall b blk hn hs
    exact ⟨h1, h2, hk.imp id fun ⟨ha1, hka, hpa⟩ => ⟨ha b ha1, hka, hpa⟩⟩

private theorem localEffect_trans_mb {m1 m2 m3 : Mem} {os1 os2 os3 : OSState}
    {mb1 mb2 mb3 a1 a2 a3 f1 f2 f3 : BlockId → Prop}
    (h12 : LocalEffect m1 m2 os1 os2 [] mb1 a1 f1)
    (h23 : LocalEffect m2 m3 os2 os3 [] mb2 a2 f2)
    (hmb : ∀ b, (m1.blocks b).isSome = true → (mb1 b ∨ mb2 b) → mb3 b)
    (ha : ∀ b, ((a1 b ∧ ¬ f2 b) ∨ a2 b) → a3 b)
    (hf : ∀ b, f3 b ↔ (f1 b ∨ (f2 b ∧ (m1.blocks b).isSome = true))) :
    LocalEffect m1 m3 os1 os3 [] mb3 a3 f3 := by
  have ht := h12.trans h23
  rcases ht with ⟨hn, hos, hp, hm, hfr, hall⟩
  refine ⟨hn, hos, ?_, ?_, ?_, ?_⟩
  · intro b hs _ hnm3 hnf3
    refine hp b hs (touchesBlock_nil b) ?_ (fun h => hnf3 ((hf b).mpr h))
    rintro (h1 | h2 | ⟨hnone, _⟩)
    · exact hnm3 (hmb b hs (Or.inl h1))
    · exact hnm3 (hmb b hs (Or.inr h2))
    · cases h : m1.blocks b <;> simp [h] at hs hnone
  · intro b blk hb htm3 hnf3
    have hmb3 : mb3 b := by
      rcases htm3 with ht | h3
      · exact False.elim (touchesBlock_nil b ht)
      · exact h3
    by_cases htm : mb1 b ∨ mb2 b ∨ ((m1.blocks b).isNone = true ∧ a1 b)
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb (Or.inr htm) (fun h => hnf3 ((hf b).mpr h))
      exact ⟨blk', hb', hmeta, fun hnm3 => False.elim (hnm3 hmb3)⟩
    · have heq := hp b (by simp [hb]) (touchesBlock_nil b) htm (fun h => hnf3 ((hf b).mpr h))
      exact ⟨blk, heq.trans hb, BlockMetaEq.refl blk, fun hnm3 => False.elim (hnm3 hmb3)⟩
  · intro b hfb
    exact hfr b ((hf b).mp hfb)
  · intro b blk hn hs
    obtain ⟨h1, h2, hk⟩ := hall b blk hn hs
    exact ⟨h1, h2, hk.imp id fun ⟨ha', hka, hpa⟩ => ⟨ha b ha', hka, hpa⟩⟩

private theorem localEffect_of_memMutRange_mb {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat}
    {mb : BlockId → Prop}
    (hmr : MemMutRange m m' b lo hi) (hblk : (m.blocks b).isSome = true) (hmb : mb b) :
    LocalEffect m m' os os [] mb (fun _ => False) (fun _ => False) :=
  localEffect_to_mb_only (LocalEffect.of_memMutRange hmr hblk)
    (fun x hx => by
      rcases hx with ⟨r, hr, hrb⟩ | hf
      · simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb; subst hrb; exact hmb
      · cases hf)
    (fun _ hf => hf)

/-! ## 2. `z_stream_s` Field / `StructAt` / Buffer Slicing Helpers -/

private theorem structAt_zStream_of_allocAt {tags : TypeEnv} {m : Mem} {bid : BlockId}
    (hle : m.nextBlock ≤ bid) {base : UInt64}
    (hok : StructLayoutOK tags zStreamSchema)
    (hsz : max 1 (sizeofTy tags zStreamCTy) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags zStreamCTy))
    (hba : base.toNat % max 1 (alignofTy tags zStreamCTy) = 0) :
    StructAt tags
      (allocAt m bid hle (max 1 (sizeofTy tags zStreamCTy)) (max 1 (alignofTy tags zStreamCTy))
        .rw .stack base (fun _ => .undef) hsz hal hba)
      bid 0 zStreamSchema true FieldVals.empty := by
  have hsz_eq : sizeofTy tags zStreamCTy = zStreamSchema.size := by
    rw [← sizeofTy_unqual]; exact hok.sizeEq
  have hal_eq : alignofTy tags zStreamCTy = zStreamSchema.align := by
    rw [← alignofTy_unqual]; exact hok.alignEq
  have hm' := allocAt_blocks_eq m bid hle (max 1 (sizeofTy tags zStreamCTy))
    (max 1 (alignofTy tags zStreamCTy)) .rw .stack base (fun _ => .undef) hsz hal hba
  have h0 : (0 : Int64).toInt = 0 := rfl
  refine ⟨hok, ⟨_, hm', fun _ => rfl, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
  · rw [inBounds_iff]
    refine ⟨by omega, ?_⟩
    rw [h0, Int.toNat_zero, Nat.zero_add]
    change zStreamSchema.size ≤ max 1 (sizeofTy tags zStreamCTy)
    rw [hsz_eq]
    exact Nat.le_max_right 1 zStreamSchema.size
  · rw [isAligned_iff]
    refine ⟨by omega, hok.alignPos, ?_⟩
    rw [h0, Int.toNat_zero, Nat.add_zero]
    change base.toNat % zStreamSchema.align = 0
    have hmax : max 1 (alignofTy tags zStreamCTy) = zStreamSchema.align := by
      rw [hal_eq]; exact Nat.max_eq_right hok.alignPos
    rwa [hmax] at hba

private theorem structAt_to_typedCell_zStream {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {vals : FieldVals}
    (hs : StructAt tags m b off zStreamSchema true vals) :
    TypedCell tags m (.ptr b off) (.structTy "z_stream_s") := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  refine ⟨b, off, blk, rfl, hb, hrw rfl, ?_, ?_⟩
  · rw [show sizeofTy tags (.structTy "z_stream_s") = zStreamSchema.size from hs.layoutOK.sizeEq]
    exact hin
  · rw [show alignofTy tags (.structTy "z_stream_s") = zStreamSchema.align from hs.layoutOK.alignEq]
    exact hal

private theorem structAt_readField?_zStream {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off zStreamSchema reqRW vals)
    (hf : zStreamSchema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) "z_stream_s" fld = some v := by
  unfold readField?
  have hfl := hs.layoutOK.fieldLayout?_some (sty := .structTy "z_stream_s") rfl hf
  simp only [hfl]
  exact hs.readField hf hv

private theorem readField?_zStream_to_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {fld : String} {fd : FieldDesc} {v : Val}
    (hok : StructLayoutOK tags zStreamSchema)
    (hf : zStreamSchema.field? fld = some fd)
    (hr : readField? tags m (.ptr b off) "z_stream_s" fld = some v) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty = some v := by
  unfold readField? at hr
  have hfl := hok.fieldLayout?_some (sty := .structTy "z_stream_s") rfl hf
  simpa [hfl] using hr

private theorem readNatField?_zStream_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags zStreamSchema)
    (hf : zStreamSchema.field? fld = some fd)
    (hu : fd.ty.unqual = .int .u32)
    (hr : readNatField? tags m (.ptr b off) "z_stream_s" fld = some n) :
    ∃ bv : BitVec IntKind.u32.bits,
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty = some (.int .u32 bv) ∧
      bv.toNat = n := by
  dsimp only [readNatField?, bind, Option.bind] at hr
  cases hrf : readField? tags m (.ptr b off) "z_stream_s" fld with
  | none => simp [hrf] at hr
  | some v =>
    rw [hrf] at hr
    have hrv := readField?_zStream_to_readVal hok hf hrf
    have hv_u32 : ∃ bv : BitVec IntKind.u32.bits, v = .int .u32 bv := by
      have hrv' : Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) (.int .u32) = some v := by
        unfold Sem.readVal at hrv ⊢
        rw [hu] at hrv
        exact hrv
      generalize Int64.ofInt (off.toInt + fd.off) = off' at hrv'
      unfold Sem.readVal at hrv'
      dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure] at hrv'
      cases hb : m.blocks b with
      | none => simp [hb] at hrv'
      | some blk =>
        rw [hb] at hrv'; dsimp only at hrv'
        cases hal : Mem.isAligned blk off' IntKind.u32.align with
        | false => simp [hal, guard, failure] at hrv'
        | true =>
          rw [hal] at hrv'
          simp only [guard, ↓reduceIte] at hrv'
          cases hrb : m.readBytes b off' IntKind.u32.bytes with
          | none => simp [hrb] at hrv'
          | some bs =>
            rw [hrb] at hrv'; dsimp only at hrv'
            cases hd : Mem.decodeInt .u32 bs with
            | none => simp [hd] at hrv'
            | some bv =>
              rw [hd] at hrv'; dsimp only at hrv'
              injection hrv' with hv
              exact ⟨bv, hv.symm⟩
    rcases hv_u32 with ⟨bv, rfl⟩
    dsimp only [IntKind.signed] at hr
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
    exact ⟨bv, hrv, hr⟩

private theorem structAt_readNatField?_u32 {tags : TypeEnv} {m : Mem} {b : BlockId}
    {vals : FieldVals} {fld : String} {fd : FieldDesc} {bv : BitVec IntKind.u32.bits}
    (hs : StructAt tags m b 0 zStreamSchema true vals)
    (hf : zStreamSchema.field? fld = some fd)
    (hv : vals fld = some (.int .u32 bv)) :
    readNatField? tags m (.ptr b 0) "z_stream_s" fld = some bv.toNat := by
  dsimp only [readNatField?, bind, Option.bind]
  rw [structAt_readField?_zStream hs hf hv]
  rfl

private theorem structAt_zStream_of_fields {tags : TypeEnv} {m : Mem} {sb : BlockId}
    {nextIn nextOut : Val} {avIn avOut : BitVec IntKind.u32.bits}
    (hok : StructLayoutOK tags zStreamSchema)
    (htc : TypedCell tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hni : readField? tags m (.ptr sb 0) "z_stream_s" "next_in" = some nextIn)
    (hai : Sem.readVal tags m sb (Int64.ofInt ((0 : Int64).toInt + 8)) uIntCTy = some (.int .u32 avIn))
    (hno : readField? tags m (.ptr sb 0) "z_stream_s" "next_out" = some nextOut)
    (hao : Sem.readVal tags m sb (Int64.ofInt ((0 : Int64).toInt + 32)) uIntCTy = some (.int .u32 avOut)) :
    StructAt tags m sb 0 zStreamSchema true
      (FieldVals.ofList [("next_in", nextIn), ("avail_in", .int .u32 avIn),
        ("next_out", nextOut), ("avail_out", .int .u32 avOut)]) := by
  have hs0 : StructAt tags m sb 0 zStreamSchema true FieldVals.empty :=
    TypedCell.to_structAt_empty hok htc
  have hrv_ni := readField?_zStream_to_readVal hok
    (fld := "next_in") (fd := ⟨"next_in", 0, .ptr (.const_ bytefCTy), 8, 8⟩) rfl hni
  have hrv_no := readField?_zStream_to_readVal hok
    (fld := "next_out") (fd := ⟨"next_out", 24, .ptr bytefCTy, 8, 8⟩) rfl hno
  refine ⟨hok, hs0.cell, fun f v hmem hv => ?_⟩
  simp only [FieldVals.ofList, list_lookup_cons, list_lookup_nil] at hv
  simp only [zStreamSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] at hv
  · cases hv; exact hrv_ni
  · cases hv; exact hai
  · cases hv
  · cases hv; exact hrv_no
  · cases hv; exact hao
  all_goals cases hv

/-- Writing `next_in`, `avail_in`, `next_out`, or `avail_out` inside `streamBid` (off 0)
preserves `DeflateStateInv`, `StreamAccumulatorsInit`, and `internal_state` fields (`gzhead`, `wrap`). -/
private theorem zStream_mut_preserves_deflate {tags : TypeEnv} {gEnv : Env} {m m' : Mem}
    {sb : BlockId} {dw : DeflateWitness} {lo hi : Nat}
    (hmut : MemMutRange m m' sb lo hi)
    (hsb_not : sb ∉ dw.ownedList)
    (hlo_hi : hi ≤ 16 ∨ (24 ≤ lo ∧ hi ≤ 40))
    (hsb_cell : TypedCell tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hok : StructLayoutOK tags zStreamSchema)
    (hdw : DeflateStateInv tags gEnv m (.ptr sb 0) dw)
    (hacc : StreamAccumulatorsInit tags m (.ptr sb 0)) :
    DeflateStateInv tags gEnv m' (.ptr sb 0) dw ∧
    StreamAccumulatorsInit tags m' (.ptr sb 0) ∧
    (∀ fld, readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    (∀ fld, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld) := by
  rcases hsb_cell with ⟨_, _, blk, hptr, hbm, _, hin, _⟩
  cases hptr
  have hsz_schema : zStreamSchema.size = 112 := rfl
  have hin_sz : 112 ≤ blk.size := by
    have h1 := inBounds_iff.mp hin
    have hsz : sizeofTy tags (.structTy "z_stream_s") = 112 := hok.sizeEq
    rw [hsz] at h1
    simpa using h1.2
  have hown_eq : ∀ b ∈ dw.ownedList, m'.blocks b = m.blocks b := fun b hb =>
    hmut.2.1 b (fun heq => hsb_not (heq ▸ hb))
  have hst_eq : m'.blocks dw.stBid = m.blocks dw.stBid :=
    hown_eq dw.stBid (by simp [DeflateWitness.ownedList])
  have hdisj_field : ∀ (fld : String) (fd : FieldDesc),
      zStreamSchema.field? fld = some fd →
      (hi ≤ fd.off ∨ fd.off + fd.sz ≤ lo) →
      readField? tags m' (.ptr sb 0) "z_stream_s" fld =
      readField? tags m (.ptr sb 0) "z_stream_s" fld := by
    intro fld fd hf hd
    obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hf
    obtain ⟨hsz_fd, _⟩ := hok.fieldSizesAligns fd hmem_fd
    obtain ⟨_, hle_sz, _, _⟩ := hok.fieldMeta hmem_fd
    rw [hsz_schema] at hle_sz
    have hfl := hok.fieldLayout?_some (sty := .structTy "z_stream_s") rfl hf
    unfold readField?
    simp only [hfl, bind, Option.bind]
    have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
    have h0_zero : (0 : Int64).toInt = 0 := rfl
    have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt = (fd.off : Int) := by
      rw [h0_zero, Int.zero_add]
      exact int64_ofInt_toInt (by omega) (by omega)
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hbm
    have hrb : ∀ len, len ≤ sizeofTy tags fd.ty →
        m'.readBytes sb (Int64.ofInt ((0 : Int64).toInt + fd.off)) len =
        m.readBytes sb (Int64.ofInt ((0 : Int64).toInt + fd.off)) len := by
      intro len hlen
      have hin1 : Mem.inBounds blk (Int64.ofInt ((0 : Int64).toInt + fd.off)) len = true :=
        inBounds_iff.mpr ⟨by rw [hoff_eq]; omega, by rw [hoff_eq]; omega⟩
      have hin2 : Mem.inBounds blk' (Int64.ofInt ((0 : Int64).toInt + fd.off)) len = true := by
        simpa [Mem.inBounds, hmeta.1] using hin1
      rw [readBytes_of_bounds hb' hin2, readBytes_of_bounds hbm hin1]
      apply congrArg some
      apply List.map_congr_left
      intro i hi_m
      have hi_lt := List.mem_range.mp hi_m
      exact hbytes ((Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt.toNat + i) (by rw [hoff_eq]; omega)
    have hal_eq : ∀ al, Mem.isAligned blk' (Int64.ofInt ((0 : Int64).toInt + fd.off)) al =
        Mem.isAligned blk (Int64.ofInt ((0 : Int64).toInt + fd.off)) al := fun al => by
      simp [Mem.isAligned, hmeta.2.2.2.2]
    generalize Int64.ofInt ((0 : Int64).toInt + fd.off) = off_g at hrb hal_eq ⊢
    unfold Sem.readVal
    cases hu : fd.ty.unqual with
    | «int» k =>
      have hk : k.bytes ≤ sizeofTy tags fd.ty := by
        rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
      simp only [CTy.intKind?, CTy.unqual, hbm, hb', hal_eq, bind, Option.bind]
      cases hal : Mem.isAligned blk off_g k.align <;>
        simp [guard, failure, hrb k.bytes hk]
    | ptr _ =>
      have hk : 8 ≤ sizeofTy tags fd.ty := by
        rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
      simp only [hbm, hb', hal_eq, bind, Option.bind]
      cases hal : Mem.isAligned blk off_g 8 <;>
        simp [guard, failure, hrb 8 hk]
    | fnPtr _ _ _ =>
      have hk : 8 ≤ sizeofTy tags fd.ty := by
        rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
      simp only [hbm, hb', hal_eq, bind, Option.bind]
      cases hal : Mem.isAligned blk off_g 8 <;>
        simp [guard, failure, hrb 8 hk]
    | array _ _ => rfl
    | enumTy _ isU =>
      let k := if isU then IntKind.u32 else IntKind.i32
      have hk : (if isU = true then IntKind.u32 else IntKind.i32).bytes ≤ sizeofTy tags fd.ty := by
        rw [← sizeofTy_unqual, hu]; cases isU <;> unfold sizeofTy sizeofAux <;> decide
      simp only [CTy.intKind?, CTy.unqual, hbm, hb', hal_eq, bind, Option.bind]
      cases hal : Mem.isAligned blk off_g (if isU = true then IntKind.u32 else IntKind.i32).align <;>
        simp [guard, failure, hrb _ hk]
    | bitField base w sh =>
      have hk : (sh + w + 7) / 8 ≤ sizeofTy tags fd.ty := by
        rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
      simp only [CTy.intKind?, bind, Option.bind]
      simp [guard, failure, hrb _ hk]
    | vaList =>
      have hk : 24 ≤ sizeofTy tags fd.ty := by
        rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
      have h24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
      simp only [h24, bind, Option.bind]; rw [hrb 24 hk]
    | bool =>
      have hk : 1 ≤ sizeofTy tags fd.ty := by
        rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
      simp only [bind, Option.bind]; rw [hrb 1 hk]
    | «void» | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
    | flt _ | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl
  have hst_f := hdisj_field "state" ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩ rfl (by dsimp only; omega)
  have hza_f := hdisj_field "zalloc" ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩ rfl (by dsimp only; omega)
  have hzf_f := hdisj_field "zfree" ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩ rfl (by dsimp only; omega)
  have hop_f := hdisj_field "opaque" ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩ rfl (by dsimp only; omega)
  have had_f := hdisj_field "adler" ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩ rfl (by dsimp only; omega)
  have hti_f := hdisj_field "total_in" ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩ rfl (by dsimp only; omega)
  have hto_f := hdisj_field "total_out" ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩ rfl (by dsimp only; omega)
  have hdt_f := hdisj_field "data_type" ⟨"data_type", 88, .int .i32, 4, 4⟩ rfl (by dsimp only; omega)
  refine ⟨hdw.congr_blocks hown_eq ⟨hst_f, hza_f, hzf_f, hop_f, had_f⟩, ?_,
    fun fld => readField?_congr_block tags hst_eq,
    fun fld => readIntField?_congr_block tags hst_eq⟩
  rcases hacc with ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
  refine ⟨⟨ti, by unfold readNatField? at hti ⊢; rw [hti_f]; exact hti⟩,
    ⟨to_, by unfold readNatField? at hto ⊢; rw [hto_f]; exact hto⟩,
    ⟨ad, by unfold readNatField? at had ⊢; rw [had_f]; exact had⟩,
    ⟨dt, by unfold readIntField? at hdt ⊢; rw [hdt_f]; exact hdt⟩⟩

private theorem deflateStateInv_unique {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {dw1 dw2 : DeflateWitness}
    (h1 : DeflateStateInv tags gEnv m strmPtr dw1)
    (h2 : DeflateStateInv tags gEnv m strmPtr dw2) : dw1 = dw2 := by
  rcases h1.1 with ⟨_, _, hst1, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwin1, _, hprev1, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhead1, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf1, _⟩, _⟩
  rcases h2.1 with ⟨_, _, hst2, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwin2, _, hprev2, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhead2, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf2, _⟩, _⟩
  rw [hst1] at hst2; injection hst2 with hst_p; injection hst_p with hst_eq
  rw [← hst_eq] at hwin2 hprev2 hhead2 hpbuf2
  rw [hwin1] at hwin2; injection hwin2 with hwin_p; injection hwin_p with hwin_eq
  rw [hprev1] at hprev2; injection hprev2 with hprev_p; injection hprev_p with hprev_eq
  rw [hhead1] at hhead2; injection hhead2 with hhead_p; injection hhead_p with hhead_eq
  rw [hpbuf1] at hpbuf2; injection hpbuf2 with hpbuf_p; injection hpbuf_p with hpbuf_eq
  cases dw1; cases dw2
  simp only at hst_eq hwin_eq hprev_eq hhead_eq hpbuf_eq
  subst hst_eq; subst hwin_eq; subst hprev_eq; subst hhead_eq; subst hpbuf_eq; rfl

private theorem readable_slice_u8 {m : Mem} {b : BlockId} {off : Int64} {len k n : Nat}
    (hr : Readable m (.ptr b off) len) (hle : k + n ≤ len) :
    Readable m (.ptr b (Int64.ofInt (off.toInt + k))) n := by
  rcases hr with ⟨b', off', blk, hptr, hb, hin, hbytes⟩
  cases hptr
  have hin' := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hoff_k : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k :=
    int64_ofInt_toInt (by omega) (by omega)
  refine ⟨b, Int64.ofInt (off.toInt + k), blk, rfl, hb,
    inBounds_iff.mpr ⟨by omega, by omega⟩, fun i hi => ?_⟩
  have heq : (Int64.ofInt (off.toInt + k)).toInt.toNat + i = off.toInt.toNat + (k + i) := by omega
  rw [heq]
  exact hbytes (k + i) (by omega)

private theorem writable_slice_u8 {m : Mem} {b : BlockId} {off : Int64} {len k n : Nat}
    (hw : Writable m (.ptr b off) len) (hle : k + n ≤ len) :
    Writable m (.ptr b (Int64.ofInt (off.toInt + k))) n := by
  rcases hw with ⟨b', off', blk, hptr, hb, hp, hin⟩
  cases hptr
  have hin' := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hoff_k : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k :=
    int64_ofInt_toInt (by omega) (by omega)
  exact ⟨b, Int64.ofInt (off.toInt + k), blk, rfl, hb, hp,
    inBounds_iff.mpr ⟨by omega, by omega⟩⟩

private theorem writable_of_blockMetaEq {m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    {blk1 blk2 : Block}
    (hw : Writable m1 (.ptr b off) len) (hb1 : m1.blocks b = some blk1)
    (hb2 : m2.blocks b = some blk2) (hmeta : BlockMetaEq blk1 blk2) :
    Writable m2 (.ptr b off) len := by
  rcases hw with ⟨_, _, blk, hptr, hb, hp, hin⟩
  cases hptr
  rw [hb1, Option.some.injEq] at hb; subst hb
  exact ⟨b, off, blk2, rfl, hb2, hmeta.2.2.1.symm ▸ hp, by simpa [Mem.inBounds, hmeta.1] using hin⟩

private theorem readable_of_blocks_eq {m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hr : Readable m1 (.ptr b off) len) (heq : m2.blocks b = m1.blocks b) :
    Readable m2 (.ptr b off) len := by
  rcases hr with ⟨_, _, blk, hptr, hb, hin, hbytes⟩
  cases hptr
  exact ⟨b, off, blk, rfl, heq.trans hb, hin, hbytes⟩

private theorem typedCell_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (ht : TypedCell tags m1 (.ptr b off) ty) (heq : m2.blocks b = m1.blocks b) :
    TypedCell tags m2 (.ptr b off) ty := by
  rcases ht with ⟨_, _, blk, hptr, hb, hp, hin, hal⟩
  cases hptr
  exact ⟨b, off, blk, rfl, heq.trans hb, hp, hin, hal⟩

private theorem evalPtrDiff_bytef_null {tags : TypeEnv} {m : Mem} :
    Sem.evalPtrDiff Zlib.Spec.zlibPointerConfig tags m .null .null bytefCTy =
      some (.int .i64 0) := rfl

private theorem evalPtrDiff_bytef_ptr {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {written : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hle : off.toInt.toNat + written ≤ blk.size) :
    Sem.evalPtrDiff Zlib.Spec.zlibPointerConfig tags m
      (.ptr b (Int64.ofInt (off.toInt + written))) (.ptr b off) bytefCTy =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits written)) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hoff_w : (Int64.ofInt (off.toInt + written)).toInt = off.toInt + written :=
    int64_ofInt_toInt (by omega) (by omega)
  have helem : (max 1 (sizeofTy tags bytefCTy) : Int) = 1 := by
    rw [sizeofTy_bytefCTy]; rfl
  unfold Sem.evalPtrDiff
  simp only [beq_self_eq_true, guard_true, hb, helem, hoff_w, bind, Option.bind]
  have hgd : (decide (0 ≤ off.toInt + ↑written) && decide (off.toInt + ↑written ≤ ↑blk.size) &&
      decide (0 ≤ off.toInt) && decide (off.toInt ≤ ↑blk.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hdiff : off.toInt + (written : Int) - off.toInt = (written : Int) := by omega
  simp only [hgd, guard_true, hdiff, Int.emod_one, beq_self_eq_true, Int.ediv_one]
  unfold Sem.ofIntExact
  have hin : IntKind.i64.inRange (written : Int) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [hin, ↓reduceIte]
  rfl

private theorem vcBinary_ptr_sub_bytef {tags : TypeEnv} {m : Mem} {p q : Val} {dv : Val}
    {K : Val → CTy → Prop}
    (hdiff : Sem.evalPtrDiff Zlib.Spec.zlibPointerConfig tags m p q bytefCTy = some dv)
    (hk : K dv (.int .i64)) :
    vcBinary Zlib.Spec.zlibPointerConfig tags m .sub p (.ptr bytefCTy) q (.ptr bytefCTy) K := by
  unfold vcBinary
  have hne : (BinOp.sub == .eq || BinOp.sub == .ne) = false := rfl
  have hi : CTy.intKind? (.ptr bytefCTy) = none := rfl
  simp only [hi, hne, Bool.and_false]
  unfold Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.and_self, ↓reduceIte, hdiff, Option.map_some]
  exact hk

private theorem strLit_zlibVersion_post {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} (hsz : "1.4.0.1-motley".utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m bid hle ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧ CString m' (.ptr bid 0) := by
  intro m'
  let blk : Block := ⟨"1.4.0.1-motley".utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hblk : m'.blocks bid = some blk := allocAt_blocks_eq m bid hle _ _ _ _ _ _ _ _ _
  have hro : ROExt m m' := by
    refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
    · intro b hb
      exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle))
    · intro b blk' hge hs
      by_cases heq : b = bid
      · subst b; rw [hblk] at hs; cases hs; exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs
        cases hs
  have hstr : m'.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize := by
    let p := m.alloc ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    have hstr0 : p.2.strlenAt p.1 0 = some "1.4.0.1-motley".utf8ByteSize :=
      strlenAt_alloc_strLit hsz rfl (by decide) (by decide)
    have hblks_eq : p.2.blocks p.1 = m'.blocks bid := by
      change p.2.blocks m.nextBlock = m'.blocks bid
      rw [alloc_blocks_eq, hblk]
    unfold Mem.strlenAt at hstr0 ⊢
    rw [← hblks_eq]
    exact hstr0
  exact ⟨hro, ⟨bid, 0, "1.4.0.1-motley".utf8ByteSize, rfl, hstr⟩⟩

private theorem u64_sub_u32_toNat (a : BitVec IntKind.u64.bits) (b : BitVec IntKind.u32.bits)
    (hle : b.toNat ≤ a.toNat) :
    (a - BitVec.ofInt IntKind.u64.bits (b.toNat : Int)).toNat = a.toNat - b.toNat := by
  have hb64 : (BitVec.ofInt IntKind.u64.bits (b.toNat : Int)).toNat = b.toNat := by
    rw [BitVec.toNat_ofInt]
    have hlt : b.toNat < 2 ^ IntKind.u64.bits := Nat.lt_trans b.isLt (by decide)
    have hmod : (b.toNat : Int) % (2 ^ IntKind.u64.bits : Nat) = (b.toNat : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
    rw [hmod, Int.toNat_natCast]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb64]; exact hle), hb64]

private theorem u32_ofInt_u64_toNat (a : BitVec IntKind.u64.bits) (hle : a.toNat ≤ 4294967295) :
    (BitVec.ofInt IntKind.u32.bits (a.toNat : Int)).toNat = a.toNat := by
  rw [BitVec.toNat_ofInt]
  have hmod : (a.toNat : Int) % (2 ^ IntKind.u32.bits : Nat) = (a.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt hle (by decide)))
  rw [hmod, Int.toNat_natCast]

private theorem zStream_nextOut_add_assoc (doff : Int64) (written delta : Nat)
    (h0 : 0 ≤ doff.toInt) (hlt : doff.toInt + (written : Int) + (delta : Int) < 2 ^ 63) :
    Int64.ofInt ((Int64.ofInt (doff.toInt + written)).toInt + delta) =
      Int64.ofInt (doff.toInt + ((written + delta : Nat) : Int)) := by
  rw [int64_ofInt_toInt (by omega) (by omega)]
  have hsum : doff.toInt + (written : Int) + (delta : Int) = doff.toInt + ((written + delta : Nat) : Int) := by
    omega
  rw [hsum]

/-! ## 3. Shared `ZlibInv` Preservation Builder for `compress.c` -/

/-- Shared `ZlibInv` preservation for all 4 `compress*` APIs: any pure-OS `LocalEffect`
mutating at most `destLen` (when writable) and `dest` (when writable and `*destLen > 0`)
preserves `ZlibInv` with unchanged `ClientView` and `owned` block set. -/
private theorem compress_localEffect_to_ZlibInv
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {dest destLen : Val} {mb : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : LocalEffect m m' os os' [] mb (fun _ => False) (fun _ => False))
    (hmb_writes : ∀ b, mb b → Zlib.Spec.writes [dest, destLen] b)
    (hmb_no_own : ∀ b, mb b → ¬ owned b)
    (hmb_rw : ∀ b, mb b → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw ∧
      (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk)
    (hno_stream : ∀ b k, (b, k) ∈ v.streams → ¬ Zlib.Spec.writes [dest, destLen] b) :
    ZlibInv prog gEnv m0 os0 v owned m' os' := by
  have hos : os' = os := heff.2.1
  rcases hInv with ⟨hbase, hall, hnon, hze, streamWits, gzWits,
    hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hinv_full : ZlibInv prog gEnv m0 os0 v owned m os :=
    ⟨hbase, hall, hnon, hze, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [] b ∧ ¬ mb b ∧ ¬ False := by
    intro b hm0b _
    refine ⟨touchesBlock_nil b, fun hmb => ?_, id⟩
    obtain ⟨_, _, _, hm0n, _⟩ := hmb_rw b hmb
    cases hm : m0.blocks b <;> simp [hm] at hm0b hm0n
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm _ hbp
    have hnmb : ¬ mb b := by
      intro hmb
      obtain ⟨blk', hb', hrw, _, _⟩ := hmb_rw b hmb
      rw [hbm, Option.some.injEq] at hb'; subst hb'
      rw [hbp] at hrw; cases hrw
    exact heff.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hnmb id
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ ¬ (p.1 ∈ p.2.ownedList) := by
    intro p hp
    exact ⟨(hst p hp).1, fun hin => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hin))⟩
  have hpair' := LocalEffect_to_ZlibInv_untouched_others' (owned' := owned) heff.to_osLocalEffect
    hsw_old hgz hroG (fun _ => True) (fun _ => True)
    (fun p hp _ => by
      have hp_mem : (p.1, p.2.kind) ∈ v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hnp_mb : ¬ mb p.1 := fun hmb => hno_stream p.1 p.2.kind hp_mem (hmb_writes p.1 hmb)
      have hnp_err : p.1 ≠ os.errnoBlk := by
        intro heq
        have hsf := (hst p hp).1.state_eq
        unfold readField? at hsf
        rw [hinv_full.toInitProps.prog_tags_eq] at hsf
        rw [fieldLayout_z_stream_s_state] at hsf
        simp only [Int64.toInt_zero, Int.zero_add] at hsf
        obtain ⟨eblk, heblk, hsz4, _, _, _⟩ := hbase.errnoValid
        rw [heq] at hsf
        unfold Sem.readVal Mem.readBytes at hsf
        simp only [CTy.unqual, heblk, bind, Option.bind] at hsf
        have hin8 : Mem.inBounds eblk 56 8 = false := by
          unfold Mem.inBounds; simp [hsz4]
        cases hal8 : Mem.isAligned eblk 56 8 with
        | false => simp [hal8, guard, failure] at hsf
        | true => simp [hal8, hin8, guard, failure] at hsf
      refine ⟨⟨touchesBlock_nil p.1, hnp_mb, id, hnp_err, fun _ => hos ▸ rfl⟩,
        fun b hb => ?_, fun ibw heq => ⟨id, fun _ => hos ▸ rfl, (hst p hp).2.2 ibw heq⟩, (hst p hp).2.1⟩
      have hbo : owned b := (hown b).mpr (mem_allOwnedList_of_stream hp hb)
      have hb_ne := (hinv_full.owned_heap_not_m0 hbo).2.2
      exact ⟨touchesBlock_nil b, fun hmb => hmb_no_own b hmb hbo, id, hbase.errnoBlkEq ▸ hb_ne,
        fun _ => hos ▸ rfl⟩)
    (fun gw hgw _ b hb => by
      have hbo : owned b := (hown b).mpr (mem_allOwnedList_of_gz hgw hb)
      have hb_ne := (hinv_full.owned_heap_not_m0 hbo).2.2
      exact ⟨touchesBlock_nil b, fun hmb => hmb_no_own b hmb hbo, id, hbase.errnoBlkEq ▸ hb_ne,
        fun _ => hos ▸ rfl⟩)
  have hpair := hpair'.1
  exact LocalEffect_to_ZlibInv hinv_full heff hm0 streamWits gzWits hms hmg hnd_v hnd_all hown
    (fun p hp => hpair.1 p hp trivial) (fun gw hgw => hpair.2 gw hgw trivial)
    (fun gw hgw => hinv_full.gzSafe_of_blocks hmg hgw (hpair'.2 gw hgw trivial _ (by simp [GzWitness.ownedList]))
      (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hinv_full.gzRest_of_blocks hmg hgw (hpair'.2 gw hgw trivial _ (by simp [GzWitness.ownedList]))) (noNewStreams (fun _ h => h))
      (Or.inl ⟨touchesBlock_nil _, fun hm => by obtain ⟨_, _, _, _, hne⟩ := hmb_rw _ hm; exact hne hbase.errnoBlkEq⟩)

/-! ## 4. `compress2_z`: Pre/Post, Loop Invariant, VCGen Proof, `FrozenCallSpec`, and `ContractSafe` -/

private theorem typedCell_of_localEffect_noFree {tags : TypeEnv} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop} {p : Val} {ty : CTy}
    (htc : TypedCell tags m p ty)
    (heff : LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False)) :
    TypedCell tags m' p ty := by
  rcases htc with ⟨b, off, blk, rfl, hb, hperm, hin, hal⟩
  by_cases ht : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 b blk hb ht id
    exact ⟨b, off, blk', rfl, hb', hmeta.2.2.1.symm ▸ hperm,
      by simpa [Mem.inBounds, hmeta.1] using hin,
      by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal⟩
  · have hnot := not_or.mp ht
    have heq := heff.2.2.1 b (by simp [hb]) hnot.1 hnot.2 id
    exact ⟨b, off, blk, rfl, heq.trans hb, hperm, hin, hal⟩

def Compress2ZPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (dest destLen source : Val) (sourceLen : BitVec 64) (level : BitVec 32),
    args = [dest, destLen, source, .int .u64 sourceLen, .int .i32 level] ∧
    (dest = .null ∨ ∃ db doff, dest = .ptr db doff) ∧
    (source = .null ∨ ∃ sb soff, source = .ptr sb soff) ∧
    (sourceLen.toNat = 0 ∨ source = .null ∨
      (Readable m source sourceLen.toNat ∧ SeparatedSlices source sourceLen.toNat destLen 8)) ∧
    (destLen = .null ∨
      ∃ dlb dloff dlen, destLen = .ptr dlb dloff ∧
        TypedCell prog.tags m destLen (.int .u64) ∧
        (m0.blocks dlb).isNone = true ∧ dlb ≠ os0.errnoBlk ∧
        readU64? m destLen = some dlen ∧
        SeparatedSlices dest dlen source sourceLen.toNat ∧
        (dest = .null ∨
          (SeparatedSlices dest dlen destLen 8 ∧
            if dlen == 0 then Readable m dest 0
            else Writable m dest dlen ∧
              (∀ db doff, dest = .ptr db doff → (m0.blocks db).isNone = true ∧ db ≠ os0.errnoBlk))))

def Compress2ZPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (dest destLen source : Val) (sourceLen : BitVec 64) (level r : BitVec 32),
    args = [dest, destLen, source, .int .u64 sourceLen, .int .i32 level] ∧
    ret = .int .i32 r ∧
    LocalEffect m m' os os' []
      (fun b => PtrBlock destLen = some b ∨
        (∃ dlen, readU64? m destLen = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b))
      (fun _ => False) (fun _ => False) ∧
    (∀ dlb dloff dlen, destLen = .ptr dlb dloff → readU64? m destLen = some dlen →
      ∃ dlen' : Nat, readU64? m' destLen = some dlen')

private def regU64Nat (s : SymState) (x : String) : Nat :=
  match s.regs.lookup x with
  | some (.int .u64 bv, _) => bv.toNat
  | _ => 0

private def stkStreamU32Nat (tags : TypeEnv) (s : SymState) (fld : String) : Nat :=
  match s.stack.lookup "stream" with
  | some (sb, _) => (readNatField? tags s.mem (.ptr sb 0) "z_stream_s" fld).getD 0
  | none => 0

private def compress2ZMeas (tags : TypeEnv) (s : SymState) : Nat :=
  regU64Nat s "left" + stkStreamU32Nat tags s "avail_out" +
  regU64Nat s "sourceLen" + stkStreamU32Nat tags s "avail_in"

private abbrev compress2ZRegs
    (leftCur : BitVec IntKind.u64.bits) (errCur : BitVec IntKind.i32.bits)
    (level : BitVec IntKind.i32.bits) (srcLenCur : BitVec IntKind.u64.bits)
    (source destLen dest : Val) : RegEnv :=
  [("left", .int .u64 leftCur, zSizeTCTy),
   ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), .const_ uIntCTy),
   ("err", .int .i32 errCur, .int .i32),
   ("level", .int .i32 level, .int .i32),
   ("sourceLen", .int .u64 srcLenCur, zSizeTCTy),
   ("source", source, .ptr (.const_ bytefCTy)),
   ("destLen", destLen, .ptr zSizeTCTy),
   ("dest", dest, .ptr bytefCTy)]

private def compress2ZLoopInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  ∃ (streamBid : BlockId) (dw : DeflateWitness) (dest : Val) (dlb : BlockId) (dloff : Int64)
    (left0 : BitVec IntKind.u64.bits) (source : Val) (srcLen0 : BitVec IntKind.u64.bits)
    (level : BitVec IntKind.i32.bits)
    (leftCur srcLenCur : BitVec IntKind.u64.bits) (errCur : BitVec IntKind.i32.bits)
    (written : Nat) (avOut : BitVec IntKind.u32.bits) (consumed : Nat) (avIn : BitVec IntKind.u32.bits)
    (nextIn nextOut : Val) (wrapCur : Int),
    s0.stack = [("stream", streamBid, zStreamCTy)] ∧
    s0.regs = compress2ZRegs left0 0 level srcLen0 source (.ptr dlb dloff) dest ∧
    s1.regs = compress2ZRegs leftCur errCur level srcLenCur source (.ptr dlb dloff) dest ∧
    LibGlobalsOk prog gEnv m0 os0 s1.mem s1.os ∧
    TypedCell prog.tags s1.mem (.ptr streamBid 0) (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv s1.mem (.ptr streamBid 0) dw ∧
    DeflateStateInv prog.tags gEnv s0.mem (.ptr streamBid 0) dw ∧
    StreamAccumulatorsInit prog.tags s1.mem (.ptr streamBid 0) ∧
    readField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
    readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "wrap" = some wrapCur ∧
    wrapCur ≠ 0 ∧
    streamBid ∉ dw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList ∧
    (m0.blocks streamBid).isNone = true ∧ streamBid ≠ os0.errnoBlk ∧
    dlb ≠ streamBid ∧ dlb ∉ dw.ownedList ∧
    TypedCell prog.tags s0.mem (.ptr dlb dloff) (.int .u64) ∧
    (m0.blocks dlb).isNone = true ∧ dlb ≠ os0.errnoBlk ∧
    StructAt prog.tags s1.mem streamBid 0 zStreamSchema true
      (FieldVals.ofList [("next_in", nextIn), ("avail_in", .int .u32 avIn),
        ("next_out", nextOut), ("avail_out", .int .u32 avOut)]) ∧
    n = leftCur.toNat + avOut.toNat + srcLenCur.toNat + avIn.toNat ∧
    written + avOut.toNat + leftCur.toNat = left0.toNat ∧
    ((dest = .null ∧ left0.toNat = 0 ∧ nextOut = .null) ∨
     (∃ db doff, dest = .ptr db doff ∧ db ≠ streamBid ∧ db ∉ dw.ownedList ∧
       ((left0.toNat = 0 ∧ Readable s0.mem dest 0 ∧ nextOut = .ptr db doff) ∨
        (left0.toNat > 0 ∧ Writable s0.mem dest left0.toNat ∧
          nextOut = .ptr db (Int64.ofInt (doff.toInt + written)))))) ∧
    consumed + avIn.toNat + srcLenCur.toNat = srcLen0.toNat ∧
    (srcLen0.toNat = 0 ∨
      (∃ srcb srcoff, source = .ptr srcb srcoff ∧ srcb ≠ streamBid ∧
        srcb ∉ dw.ownedList ∧ SeparatedSlices dest left0.toNat source srcLen0.toNat ∧
        Readable s1.mem source srcLen0.toNat ∧
        nextIn = .ptr srcb (Int64.ofInt (srcoff.toInt + consumed)))) ∧
    LocalEffect s0.mem s1.mem s0.os s1.os []
      (fun b => b = streamBid ∨ b ∈ dw.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest = some b))
      (fun _ => False) (fun _ => False) ∧
    DeflateRestSlack prog.tags s1.mem dw

private def compress2ZAnnCfg (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnConfig where
  stkVars := ["stream"]
  loops := fun i =>
    if i == 0 then some ⟨compress2ZLoopInv prog gEnv m0 os0, compress2ZMeas prog.tags⟩
    else none

private def compress2ZAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  annotateCStmt (compress2ZAnnCfg prog gEnv m0 os0) Zlib.Compress.compressTU_fn_compress2_z.body

private theorem compress2ZAnn_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (compress2ZAnn prog gEnv m0 os0).erase = Zlib.Compress.compressTU_fn_compress2_z.body :=
  erase_annotateCStmt _ _

private theorem compress2ZSpecs_deflateInit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
      SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (fun _ => none)
        hd.deflateEnd.spec) hd.deflate.spec) hd.deflateInit_.spec
    specs.toContracts "deflateInit_" = some hd.deflateInit_.spec.toCallContract := by
  intro specs
  have h1 : specs "deflateInit_" = some hd.deflateInit_.spec := by
    change SpecEnv.insert _ hd.deflateInit_.spec "deflateInit_" = some hd.deflateInit_.spec
    have hs : hd.deflateInit_.spec.sym = "deflateInit_" := hd.deflateInit_.sym_eq
    rw [← hs]
    exact SpecEnv.insert_self _ hd.deflateInit_.spec
  simp [SpecEnv.toContracts, h1]

private theorem compress2ZSpecs_deflate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
      SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (fun _ => none)
        hd.deflateEnd.spec) hd.deflate.spec) hd.deflateInit_.spec
    specs.toContracts "deflate" = some hd.deflate.spec.toCallContract := by
  intro specs
  have h1 : specs "deflate" = some hd.deflate.spec := by
    change SpecEnv.insert (SpecEnv.insert _ hd.deflate.spec) hd.deflateInit_.spec "deflate" = some hd.deflate.spec
    rw [SpecEnv.insert_ne _ _ (by rw [hd.deflateInit_.sym_eq]; decide)]
    have hs : hd.deflate.spec.sym = "deflate" := hd.deflate.sym_eq
    rw [← hs]
    exact SpecEnv.insert_self _ hd.deflate.spec
  simp [SpecEnv.toContracts, h1]

private theorem compress2ZSpecs_deflateEnd {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
      SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (fun _ => none)
        hd.deflateEnd.spec) hd.deflate.spec) hd.deflateInit_.spec
    specs.toContracts "deflateEnd" = some hd.deflateEnd.spec.toCallContract := by
  intro specs
  have h1 : specs "deflateEnd" = some hd.deflateEnd.spec := by
    change SpecEnv.insert (SpecEnv.insert (SpecEnv.insert _ hd.deflateEnd.spec) hd.deflate.spec)
      hd.deflateInit_.spec "deflateEnd" = some hd.deflateEnd.spec
    rw [SpecEnv.insert_ne _ _ (by rw [hd.deflateInit_.sym_eq]; decide)]
    rw [SpecEnv.insert_ne _ _ (by rw [hd.deflate.sym_eq]; decide)]
    have hs : hd.deflateEnd.spec.sym = "deflateEnd" := hd.deflateEnd.sym_eq
    rw [← hs]
    exact SpecEnv.insert_self _ hd.deflateEnd.spec
  simp [SpecEnv.toContracts, h1]

local macro "vc_split" : tactic => `(tactic| (
  try simp only [vcBranch_ite_decide, vcBranch_ite_bool, vcBranch_bool_not, vcBranch_ite_int,
    vcBranch_int, vcBranch_ptr, vcBranch_null, vcBranch_fnPtr,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor))

set_option maxHeartbeats 3200000 in
private theorem compress2_z_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
      SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (fun _ => none)
        hd.deflateEnd.spec) hd.deflate.spec) hd.deflateInit_.spec
    vcFn prog Zlib.Spec.zlibPointerConfig specs Zlib.Compress.compressTU_fn_compress2_z
      (compress2ZAnn prog gEnv m0 os0)
      (Compress2ZPre prog gEnv m0 os0) (Compress2ZPost prog gEnv m0 os0) := by
  intro specs m os args _ _ hpre
  rcases hpre with ⟨hlib0, dest, destLen, source, sourceLen, level, rfl,
    hdest_ty, hsrc_ty, hsrc_pre, hdl_pre⟩
  have hokZ : StructLayoutOK prog.tags zStreamSchema := zStreamLayoutOK_of_init h
  have hszZ : sizeofTy prog.tags zStreamCTy = 112 := sizeofTy_zStreamCTy prog.tags h.base.prog_tags_eq
  have halZ : alignofTy prog.tags zStreamCTy = 8 := alignofTy_zStreamCTy prog.tags h.base.prog_tags_eq
  have hszZ_lt : max 1 (sizeofTy prog.tags zStreamCTy) < ptrDiffLimit := by rw [hszZ]; decide
  have halZ_pos : 0 < max 1 (alignofTy prog.tags zStreamCTy) := by rw [halZ]; decide
  -- Unfold function body and `annotateCStmt` up to `stackDecl stream`
  unfold vcStmt
  dsimp only [compress2ZAnn, compress2ZAnnCfg, Zlib.Compress.compressTU_fn_compress2_z,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.contains, List.elem, List.zip, List.zipWith, List.take,
    List.reverse, List.reverseAux, List.map, List.length, String.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk]
  dsimp only [vcDeclList, RegEnv.lookup]
  refine ⟨hszZ_lt, halZ_pos, rfl, fun streamBid hle_sb baseSb hba_sb => ?_⟩
  let m_stk := allocAt m streamBid hle_sb (max 1 (sizeofTy prog.tags zStreamCTy))
    (max 1 (alignofTy prog.tags zStreamCTy)) .rw .stack baseSb (fun _ => .undef)
    hszZ_lt halZ_pos hba_sb
  have hsb_fresh : (m0.blocks streamBid).isNone = true ∧ streamBid ≠ os0.errnoBlk :=
    m0_fresh_of_ge_nextBlock hlib0 hle_sb
  have hlib_stk : LibGlobalsOk prog gEnv m0 os0 m_stk os :=
    libGlobalsOk_of_allocAt hle_sb hlib0
  have hsb_agree : ∀ b, b ≠ streamBid → m_stk.blocks b = m.blocks b := fun b hne =>
    allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne
  have hsb_next : m_stk.nextBlock = streamBid + 1 :=
    allocAt_nextBlock _ _ _ _ _ _ _ _ _ _ _ _
  have hsb_stk_kind : ∃ blk, m_stk.blocks streamBid = some blk ∧ blk.kind = .stack :=
    ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩
  have hs_stk : StructAt prog.tags m_stk streamBid 0 zStreamSchema true FieldVals.empty :=
    structAt_zStream_of_allocAt hle_sb hokZ hszZ_lt halZ_pos hba_sb
  -- Early-return postcondition for `return Z_STREAM_ERROR`
  have hret_stream_err :
      Compress2ZPost prog gEnv m0 os0 m os
        [dest, destLen, source, .int .u64 sourceLen, .int .i32 level]
        (.int .i32 (BitVec.ofInt 32 (-2))) (m_stk.freeStack [streamBid]) os := by
    have heff_err : LocalEffect m (m_stk.freeStack [streamBid]) os os []
        (fun b => PtrBlock destLen = some b ∨
          (∃ dlen, readU64? m destLen = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b))
        (fun _ => False) (fun _ => False) :=
      localEffect_drop_fresh_stack_block hle_sb hsb_next hsb_agree hsb_stk_kind
        ((LocalEffect.refl m_stk os).mono (fun _ _ h => h) (fun _ h => h)
          (fun _ hf => False.elim hf) (fun _ hf => hf))
    refine ⟨rfl, libGlobalsOk_of_freeStack_fresh hlib_stk hsb_fresh.1 hsb_fresh.2,
      dest, destLen, source, sourceLen, level, BitVec.ofInt 32 (-2), rfl, rfl, heff_err, ?_⟩
    intro dlb dloff dlen hdl hrd
    have hdl_eq : (m_stk.freeStack [streamBid]).blocks dlb = m.blocks dlb := by
      rw [hdl] at hrd
      rcases readU64?_to_readVal (tags := prog.tags) (ty := .int .u64) rfl hrd with ⟨bv, hrv, _⟩
      have hne : dlb ≠ streamBid := by
        cases hbm : m.blocks dlb with
        | none => unfold Sem.readVal at hrv; simp [CTy.unqual, hbm] at hrv
        | some _ => exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hbm) hle_sb)
      rw [freeStack_blocks_not_mem _ _ (by simp [hne]), hsb_agree dlb hne]
    exact ⟨dlen, by rw [hdl, readU64?_congr_block hdl_eq, ← hdl]; exact hrd⟩
  -- Unfold `int err; const uInt max = (uInt)-1; z_size_t left;`
  -- leaving `[stmt_guard] ++ rest` as a statement list!
  let s_pre : SymState :=
    { regs := [("left", .undef, zSizeTCTy),
               ("max", .int .u32 (BitVec.ofInt 32 (-1)), .const_ uIntCTy),
               ("err", .undef, .int .i32),
               ("level", .int .i32 level, .int .i32),
               ("sourceLen", .int .u64 sourceLen, zSizeTCTy),
               ("source", source, .ptr (.const_ bytefCTy)),
               ("destLen", destLen, .ptr zSizeTCTy),
               ("dest", dest, .ptr bytefCTy)]
      stack := [("stream", streamBid, zStreamCTy)]
      mem := m_stk
      os := os }
  change vcStmtListGen true prog Zlib.Spec.zlibPointerConfig specs.toContracts
    (prog.fnStatics "compress2_z" ++ prog.globalEnv) (.int .i32) _
    { regs := _, stack := [("stream", streamBid, zStreamCTy)], mem := m_stk, os := os } _
  refine vcStmtListGen_append (ss1 := [_, _, _]) (ss2 := _) (J := fun s => s = s_pre)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · vc_unfold_to_loop
    refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, by decide, ?_⟩
    vc_unfold_to_loop
    refine ⟨by simp [sizeofTy, IntKind.bytes]; decide,
      by simp [alignofTy, IntKind.align]; decide, ⟨_, rfl⟩, fun bv' hbv' => ?_⟩
    subst bv'
    refine ⟨by rw [sizeofTy_u64_alias prog.tags zSizeTCTy rfl]; decide,
      by rw [alignofTy_u64_alias prog.tags zSizeTCTy rfl]; decide, rfl⟩
  intro s_pre' hs_pre'
  subst hs_pre'
  -- Split `[if (...) return Z_STREAM_ERROR;] ++ ss_after_guard` with `vcStmtListGen_append`
  let J_guard : SymState → Prop := fun s =>
    s = s_pre ∧
    ∃ (dlb : BlockId) (dloff : Int64) (dlenBv : BitVec 64),
      destLen = .ptr dlb dloff ∧
      TypedCell prog.tags m_stk (.ptr dlb dloff) (.int .u64) ∧
      (m0.blocks dlb).isNone = true ∧ dlb ≠ os0.errnoBlk ∧ dlb ≠ streamBid ∧
      readU64? m (.ptr dlb dloff) = some dlenBv.toNat ∧
      Sem.readVal prog.tags m_stk dlb dloff zSizeTCTy = some (.int .u64 dlenBv) ∧
      (sourceLen.toNat = 0 ∨
        ∃ srcb srcoff, source = .ptr srcb srcoff ∧
          Readable m source sourceLen.toNat ∧ SeparatedSlices source sourceLen.toNat (.ptr dlb dloff) 8) ∧
      SeparatedSlices dest dlenBv.toNat source sourceLen.toNat ∧
      ((dest = .null ∧ dlenBv.toNat = 0) ∨
        ∃ db doff, dest = .ptr db doff ∧ SeparatedSlices dest dlenBv.toNat (.ptr dlb dloff) 8 ∧
          ((dlenBv.toNat = 0 ∧ Readable m dest 0) ∨
           (dlenBv.toNat > 0 ∧ Writable m dest dlenBv.toNat ∧
             (m0.blocks db).isNone = true ∧ db ≠ os0.errnoBlk)))
  refine vcStmtListGen_append (ss1 := [_]) (ss2 := _) (J := J_guard)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · -- Part A: Initial argument validation guard `if (...) return Z_STREAM_ERROR;`
    have hgt_u64 : ∀ (x : BitVec IntKind.u64.bits) (K : Val → CTy → Prop),
        (x.toNat > 0 → K (.int .i32 1) (.int .i32)) →
        (x.toNat = 0 → K (.int .i32 0) (.int .i32)) →
        vcBinary Zlib.Spec.zlibPointerConfig prog.tags m_stk .gt
          (.int .u64 x) (.int .u64) (Sem.ofIntCast .i32 0) (.int .i32) K := by
      intro x K hpos hzero
      vc_unfold_to_loop
      by_cases hx : x.toNat = 0
      · have h0 : ¬ ((0 : Int) < 0) := by decide
        simpa [hx, h0] using hzero hx
      · have hgt : 0 < x.toNat := Nat.pos_of_ne_zero hx
        simpa [hgt] using hpos hgt
    have hnull_eq0 : ∀ (el : CTy) K, K (.int .i32 1) (.int .i32) →
        vcBinary Zlib.Spec.zlibPointerConfig prog.tags m_stk .eq .null (CTy.ptr el).decay (Sem.ofIntCast .i32 0) (.int .i32) K :=
      fun _ _ hK => by simp only [Sem.ofIntCast, bv_ofInt_zero, vcBinary_null_zero_eq]; exact hK
    have hptr_eq0 : ∀ (b : BlockId) (off : Int64) (el : CTy) K, K (.int .i32 0) (.int .i32) →
        vcBinary Zlib.Spec.zlibPointerConfig prog.tags m_stk .eq (.ptr b off) (CTy.ptr el).decay (Sem.ofIntCast .i32 0) (.int .i32) K :=
      fun _ _ _ _ hK => by simp only [Sem.ofIntCast, bv_ofInt_zero, vcBinary_ptr_zero_eq]; exact hK
    let retErr : SymState → Prop := fun s =>
      vcStmtGen true prog Zlib.Spec.zlibPointerConfig specs.toContracts
        (prog.fnStatics "compress2_z" ++ prog.globalEnv) (.int .i32)
        { normal := J_guard, onBreak := fun _ => False, onContinue := fun _ => False,
          onReturn := fun rv m' os' => Compress2ZPost prog gEnv m0 os0 m os
            [dest, destLen, source, .int .u64 sourceLen, .int .i32 level] rv m' os',
          onGoto := fun _ _ => False }
        s (.returnStmt (some (.paren (.unary .neg (.lit 2)))))
    have hret_err : retErr s_pre := by
      dsimp only [retErr, s_pre, zSizeTCTy, bytefCTy, uIntCTy]
      vc_unfold_to_loop
      refine ⟨by decide, ?_⟩
      exact hret_stream_err
    -- Helper for checking `destLen == Z_NULL || (*destLen > 0 && dest == Z_NULL)` when `source` passed
    have hcheck_dl :
        (sourceLen.toNat = 0 ∨
          ∃ srcb srcoff, source = .ptr srcb srcoff ∧
            Readable m source sourceLen.toNat ∧ SeparatedSlices source sourceLen.toNat destLen 8) →
        vcExprR prog Zlib.Spec.zlibPointerConfig specs.toContracts
          (prog.fnStatics "compress2_z" ++ prog.globalEnv) s_pre [] []
          (.binary .eq (.var "destLen") (.lit 0))
          (fun v2 _ s2 _ _ => vcBranch v2
            (vcBranch (.int .i32 1)
              (vcBranch (.int .i32 1) (retErr s2) (J_guard s2))
              (vcExprR prog Zlib.Spec.zlibPointerConfig specs.toContracts
                (prog.fnStatics "compress2_z" ++ prog.globalEnv) s2 [] []
                (.paren (.logAnd (.binary .gt (.deref (.var "destLen")) (.lit 0))
                  (.binary .eq (.var "dest") (.lit 0))))
                (fun v3 _ s3 _ _ => vcBranch v3
                  (vcBranch (.int .i32 1) (retErr s3) (J_guard s3))
                  (vcBranch (.int .i32 0) (retErr s3) (J_guard s3)))))
            (vcBranch (.int .i32 0)
              (vcBranch (.int .i32 1) (retErr s2) (J_guard s2))
              (vcExprR prog Zlib.Spec.zlibPointerConfig specs.toContracts
                (prog.fnStatics "compress2_z" ++ prog.globalEnv) s2 [] []
                (.paren (.logAnd (.binary .gt (.deref (.var "destLen")) (.lit 0))
                  (.binary .eq (.var "dest") (.lit 0))))
                (fun v3 _ s3 _ _ => vcBranch v3
                  (vcBranch (.int .i32 1) (retErr s3) (J_guard s3))
                  (vcBranch (.int .i32 0) (retErr s3) (J_guard s3)))))) := by
      intro hsrc_ok
      rcases hdl_pre with rfl | ⟨dlb, dloff, dlen, rfl, hdl_tc, hdl_m0, hdl_err, hdl_rd, hsep_ds, hdest_post⟩
      · rw [vcExprR_binary_mk, vcExprR_var_mk]
        dsimp only [s_pre, zSizeTCTy, bytefCTy, uIntCTy, RegEnv.lookup, vcVarCont]
        simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
          val_null_ne_undef, true_and]
        rw [vcExprR_lit_mk]
        apply hnull_eq0
        rw [vcBranch_int, vcBranch_int, vcBranch_int]
        exact ⟨fun _ => ⟨fun _ => ⟨fun _ => hret_err, fun h0 => False.elim (h0 (by decide))⟩,
          fun h0 => False.elim (h0 (by decide))⟩,
          fun h0 => False.elim (h0 (by decide))⟩
      · rcases hdl_tc with ⟨_, _, dlblk, hptr_dl, hdl_b, hdl_p, hdl_in, hdl_al⟩
        cases hptr_dl
        have hdl_ne_sb : dlb ≠ streamBid :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdl_b) hle_sb)
        have hdl_tc_stk : TypedCell prog.tags m_stk (.ptr dlb dloff) (.int .u64) :=
          typedCell_of_blocks_eq ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩
            (hsb_agree dlb hdl_ne_sb)
        have hdl_rd_stk : readU64? m_stk (.ptr dlb dloff) = some dlen := by
          rw [readU64?_congr_block (hsb_agree dlb hdl_ne_sb)]; exact hdl_rd
        obtain ⟨dlenBv, hdl_rv_stk, hdlen_eq⟩ :=
          readU64?_to_readVal (tags := prog.tags) (ty := zSizeTCTy) rfl hdl_rd_stk
        rw [vcExprR_binary_mk, vcExprR_var_mk]
        dsimp only [s_pre, zSizeTCTy, bytefCTy, uIntCTy, RegEnv.lookup, vcVarCont]
        simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
          val_ptr_ne_undef, true_and]
        rw [vcExprR_lit_mk]
        apply hptr_eq0
        rw [vcBranch_int]
        refine ⟨fun h0 => False.elim (h0 rfl), fun _ => ?_⟩
        rw [vcBranch_int]
        refine ⟨fun h0 => False.elim (h0 rfl), fun _ => ?_⟩
        rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_deref_mk, vcExprR_var_mk]
        dsimp only [RegEnv.lookup, vcVarCont, CTy.decay]
        simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
          val_ptr_ne_undef, true_and]
        unfold vcReadDerefPlace; dsimp only
        refine ⟨rfl, ⟨dlblk, (hsb_agree dlb hdl_ne_sb).trans hdl_b⟩, by rintro _ ⟨⟩, ?_⟩
        have hrv_match : ∀ (P : Val → Prop) (Q : Prop), P (.int .u64 dlenBv) →
            (match Sem.readVal prog.tags m_stk dlb dloff zSizeTCTy with | some v => P v | none => Q) :=
          fun P _ hP => by rw [hdl_rv_stk]; exact hP
        apply hrv_match
        rw [vcExprR_lit_mk]
        dsimp only [CTy.decay, CTy.unqual]
        apply hgt_u64 dlenBv
        · intro hdpos
          have hdpos' : dlenBv.toNat > 0 := hdpos
          rw [vcBranch_int]
          refine ⟨fun _ => ?_, fun h0 => False.elim (h0 (by decide))⟩
          rcases hdest_ty with rfl | ⟨db, doff, rfl⟩
          · rw [vcExprR_binary_mk, vcExprR_var_mk]
            dsimp only [RegEnv.lookup, vcVarCont]
            simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
              val_null_ne_undef, true_and]
            rw [vcExprR_lit_mk]
            apply hnull_eq0
            rw [vcBranch_int, vcBranch_int, vcBranch_int]
            exact ⟨fun _ => ⟨fun _ => ⟨fun _ => hret_err, fun h0 => False.elim (h0 (by decide))⟩,
              fun h0 => False.elim (h0 (by decide))⟩,
              fun h0 => False.elim (h0 (by decide))⟩
          · rw [vcExprR_binary_mk, vcExprR_var_mk]
            dsimp only [RegEnv.lookup, vcVarCont]
            simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
              val_ptr_ne_undef, true_and]
            rw [vcExprR_lit_mk]
            apply hptr_eq0
            rw [vcBranch_int, vcBranch_int, vcBranch_int]
            refine ⟨fun h0 => False.elim (h0 rfl), fun _ => ⟨fun h0 => False.elim (h0 rfl), fun _ =>
              ⟨fun h0 => False.elim (h0 rfl), fun _ => ?_⟩⟩⟩
            refine ⟨rfl, dlb, dloff, dlenBv, rfl, hdl_tc_stk, hdl_m0, hdl_err, hdl_ne_sb,
              hdlen_eq ▸ hdl_rd, hdl_rv_stk, hsrc_ok, hdlen_eq ▸ hsep_ds, ?_⟩
            rcases hdest_post with hnull | ⟨hsep, hcond⟩
            · cases hnull
            · have hdne0 : (dlen == 0) = false := beq_false_of_ne (by omega)
              simp only [hdne0, Bool.false_eq_true, ↓reduceIte] at hcond
              exact Or.inr ⟨db, doff, rfl, hdlen_eq ▸ hsep, Or.inr ⟨by omega, hdlen_eq ▸ hcond.1, hcond.2 db doff rfl⟩⟩
        · intro hd0
          have hd0' : dlenBv.toNat = 0 := hd0
          have hdlen0 : dlen = 0 := by omega
          rw [vcBranch_int, vcBranch_int, vcBranch_int]
          refine ⟨fun h0 => False.elim (h0 rfl), fun _ => ⟨fun h0 => False.elim (h0 rfl), fun _ =>
            ⟨fun h0 => False.elim (h0 rfl), fun _ => ?_⟩⟩⟩
          refine ⟨rfl, dlb, dloff, dlenBv, rfl, hdl_tc_stk, hdl_m0, hdl_err, hdl_ne_sb,
            hdlen_eq ▸ hdl_rd, hdl_rv_stk, hsrc_ok, hdlen_eq ▸ hsep_ds, ?_⟩
          rcases hdest_post with rfl | ⟨hsep, hcond⟩
          · exact Or.inl ⟨rfl, hd0'⟩
          · rcases hdest_ty with rfl | ⟨db, doff, rfl⟩
            · exact Or.inl ⟨rfl, hd0'⟩
            · simp only [hdlen0, beq_self_eq_true, ↓reduceIte] at hcond
              exact Or.inr ⟨db, doff, rfl, hdlen_eq ▸ hsep, Or.inl ⟨hd0', hcond⟩⟩
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk,
      vcExprR_logOr_mk, vcExprR_logOr_mk, vcExprR_paren_mk, vcExprR_logAnd_mk,
      vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [s_pre, zSizeTCTy, bytefCTy, uIntCTy, RegEnv.lookup, vcVarCont]
    simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy_typedef, isScalarPlaceTy_int,
      List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨by rintro ⟨⟩, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, CTy.unqual]
    apply hgt_u64 sourceLen
    · intro hsrc_pos
      rw [vcBranch_int]
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 (by decide))⟩
      rcases hsrc_ty with rfl | ⟨srcb, srcoff, rfl⟩
      · rw [vcExprR_binary_mk, vcExprR_var_mk]
        dsimp only [RegEnv.lookup, vcVarCont]
        simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
          val_null_ne_undef, true_and]
        rw [vcExprR_lit_mk]
        apply hnull_eq0
        rw [vcBranch_int, vcBranch_int, vcBranch_int, vcBranch_int]
        exact ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => hret_err, fun h0 => False.elim (h0 (by decide))⟩,
          fun h0 => False.elim (h0 (by decide))⟩,
          fun h0 => False.elim (h0 (by decide))⟩,
          fun h0 => False.elim (h0 (by decide))⟩
      · rw [vcExprR_binary_mk, vcExprR_var_mk]
        dsimp only [RegEnv.lookup, vcVarCont]
        simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
          val_ptr_ne_undef, true_and]
        rw [vcExprR_lit_mk]
        apply hptr_eq0
        rw [vcBranch_int]
        refine ⟨fun h0 => False.elim (h0 rfl), fun _ => ?_⟩
        rw [vcBranch_int]
        refine ⟨fun h0 => False.elim (h0 rfl), fun _ => ?_⟩
        have hsrc_ok : sourceLen.toNat = 0 ∨
            ∃ srcb' srcoff', Val.ptr srcb srcoff = .ptr srcb' srcoff' ∧
              Readable m (.ptr srcb srcoff) sourceLen.toNat ∧
              SeparatedSlices (.ptr srcb srcoff) sourceLen.toNat destLen 8 := by
          rcases hsrc_pre with h0 | hnull | ⟨hr, hsep_sd⟩
          · exact Or.inl h0
          · cases hnull
          · exact Or.inr ⟨srcb, srcoff, rfl, hr, hsep_sd⟩
        exact hcheck_dl hsrc_ok
    · intro hs0
      rw [vcBranch_int]
      refine ⟨fun h0 => False.elim (h0 rfl), fun _ => ?_⟩
      rw [vcBranch_int]
      refine ⟨fun h0 => False.elim (h0 rfl), fun _ => ?_⟩
      exact hcheck_dl (Or.inl hs0)
  · -- Part B: Post-guard body (reached ONCE with all validated preconditions!)
    intro s_g ⟨hs_eq, dlb, dloff, dlenBv, hdl_eq, hdl_tc_stk, hdl_m0, hdl_err, hdl_ne_sb,
      hdl_rd_m, hdl_rv_stk, hsrc_ok, hsep_ds_g, hdest_ok⟩
    subst hs_eq; subst hdl_eq
    -- `left = *destLen;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    dsimp only [s_pre, zSizeTCTy, bytefCTy, uIntCTy]
    vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
    unfold vcReadDerefPlace; dsimp only
    have hdl_blk_stk : ∃ blk, m_stk.blocks dlb = some blk := by
      rcases hdl_tc_stk with ⟨_, _, blk, hptr, hb, _⟩; cases hptr; exact ⟨blk, hb⟩
    refine ⟨rfl, hdl_blk_stk, by rintro _ ⟨⟩, ?_⟩
    have hrv_match2 : ∀ (P : Val → Prop) (Q : Prop), P (.int .u64 dlenBv) →
        (match Sem.readVal prog.tags m_stk dlb dloff zSizeTCTy with | some v => P v | none => Q) :=
      fun P _ hP => by rw [hdl_rv_stk]; exact hP
    apply hrv_match2
    vc_unfold_to_loop; vc_unfold_to_loop
    have hcast_dlen : ∀ K, K (.int .u64 dlenBv) zSizeTCTy → vcCast m_stk zSizeTCTy (.int .u64 dlenBv) K := by
      intro K hK
      rw [vcCast_int (k := .u64) (bv := dlenBv)]
      simpa [vcPureCast?, zSizeTCTy, CTy.intKind?, CTy.isVoid, CTy.unqual,
        Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat] using hK
    apply hcast_dlen
    refine ⟨⟨dlenBv, rfl⟩, fun v' hv' => ?_⟩
    subst v'
    -- `*destLen = 0;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
    obtain ⟨m_dl0, hwr_dl0, hrd_dl0, hdl_tc_dl0, hmut_dl0⟩ :=
      writeVal_u64_of_typedCell (tags := prog.tags) (ty := zSizeTCTy) (bv := 0) rfl rfl hdl_tc_stk
    unfold vcAssignPlaceFinish; dsimp only
    refine ⟨hdl_blk_stk, by rintro _ ⟨⟩, ?_⟩
    vc_unfold_to_loop
    refine ⟨⟨_, rfl⟩, ?_⟩
    have hwr_dl0_match : ∀ (P : Mem → Prop), P m_dl0 →
        (match Sem.writeVal m_stk dlb dloff zSizeTCTy (.int .u64 (BitVec.ofInt IntKind.u64.bits 0)) with
         | some m' => P m' | none => False) := by
      intro P hP
      have h0 : Sem.writeVal m_stk dlb dloff zSizeTCTy (.int .u64 (BitVec.ofInt IntKind.u64.bits 0)) = some m_dl0 := hwr_dl0
      rw [h0]; exact hP
    apply hwr_dl0_match
    have hdl_some_stk : (m_stk.blocks dlb).isSome = true := by
      rcases hdl_blk_stk with ⟨_, hb⟩; simp [hb]
    have heff_dl0 : LocalEffect m_stk m_dl0 os os [] (fun b => b = streamBid ∨ b = dlb)
        (fun _ => False) (fun _ => False) :=
      localEffect_of_memMutRange_mb hmut_dl0 hdl_some_stk (Or.inr rfl)
    have hlib_dl0 : LibGlobalsOk prog gEnv m0 os0 m_dl0 os :=
      libGlobalsOk_of_memMutRange hlib_stk hmut_dl0 hdl_m0 hdl_err
    have hs_dl0 : StructAt prog.tags m_dl0 streamBid 0 zStreamSchema true FieldVals.empty :=
      hs_stk.of_memMut_ne hmut_dl0 (Ne.symm hdl_ne_sb)
    -- `stream.zalloc = (alloc_func)0;`
    vc_member_write
    vc_unfold_to_loop
    refine StructAt.vc_write_match_by_mem hs_dl0
      (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩)
      (by simp [zStreamSchema]) rfl rfl rfl (by intro _ h; cases h) ?_
    vc_unfold_to_loop
    refine ⟨Or.inl rfl, fun m_z1 hwr_z1 hs_z1 hmut_z1 => ?_⟩
    -- `stream.zfree = (free_func)0;`
    vc_member_write
    vc_unfold_to_loop
    refine StructAt.vc_write_match_by_mem hs_z1
      (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
      (by simp [zStreamSchema]) rfl rfl rfl (by intro _ h; cases h) ?_
    vc_unfold_to_loop
    refine ⟨Or.inl rfl, fun m_z2 hwr_z2 hs_z2 hmut_z2 => ?_⟩
    -- `stream.opaque = (voidpf)0;`
    vc_member_write
    vc_unfold_to_loop
    refine StructAt.vc_write_match_by_mem hs_z2
      (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
      (by simp [zStreamSchema]) rfl rfl rfl (by intro _ h; cases h) ?_
    vc_unfold_to_loop
    refine ⟨Or.inl rfl, fun m_z3 hwr_z3 hs_z3 hmut_z3 => ?_⟩
    have hsb_some_dl0 : (m_dl0.blocks streamBid).isSome = true := by
      rcases hs_dl0.blk_some with ⟨_, hb⟩; simp [hb]
    have hsb_some_z1 : (m_z1.blocks streamBid).isSome = true := by
      rcases hs_z1.blk_some with ⟨_, hb⟩; simp [hb]
    have hsb_some_z2 : (m_z2.blocks streamBid).isSome = true := by
      rcases hs_z2.blk_some with ⟨_, hb⟩; simp [hb]
    have heff_z1 : LocalEffect m_stk m_z1 os os [] (fun b => b = streamBid ∨ b = dlb)
        (fun _ => False) (fun _ => False) :=
      localEffect_trans_mb heff_dl0 (localEffect_of_memMutRange_mb hmut_z1 hsb_some_dl0 (Or.inl rfl))
        (fun _ _ h => by rcases h with h | h <;> exact h) (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h)
        (fun _ => by simp)
    have heff_z2 : LocalEffect m_stk m_z2 os os [] (fun b => b = streamBid ∨ b = dlb)
        (fun _ => False) (fun _ => False) :=
      localEffect_trans_mb heff_z1 (localEffect_of_memMutRange_mb hmut_z2 hsb_some_z1 (Or.inl rfl))
        (fun _ _ h => by rcases h with h | h <;> exact h) (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h)
        (fun _ => by simp)
    have heff_z3 : LocalEffect m_stk m_z3 os os [] (fun b => b = streamBid ∨ b = dlb)
        (fun _ => False) (fun _ => False) :=
      localEffect_trans_mb heff_z2 (localEffect_of_memMutRange_mb hmut_z3 hsb_some_z2 (Or.inl rfl))
        (fun _ _ h => by rcases h with h | h <;> exact h) (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h)
        (fun _ => by simp)
    have hlib_z3 : LibGlobalsOk prog gEnv m0 os0 m_z3 os :=
      libGlobalsOk_of_memMutRange
        (libGlobalsOk_of_memMutRange
          (libGlobalsOk_of_memMutRange hlib_dl0 hmut_z1 hsb_fresh.1 hsb_fresh.2)
          hmut_z2 hsb_fresh.1 hsb_fresh.2)
        hmut_z3 hsb_fresh.1 hsb_fresh.2
    have hdl_eq_z3 : m_z3.blocks dlb = m_dl0.blocks dlb := by
      rw [hmut_z3.2.1 dlb hdl_ne_sb, hmut_z2.2.1 dlb hdl_ne_sb, hmut_z1.2.1 dlb hdl_ne_sb]
    -- `err = deflateInit_(&stream, level, "1.4.0.1-motley", (int)sizeof(z_stream));`
    vc_unfold_to_loop
    have hlu_di : (prog.fnStatics "compress2_z" ++ prog.globalEnv).lookup "deflateInit_" = none :=
      baseEnv_lookup_none h h.prog_fnStatics_compress2_z (by decide)
    have henum_di : Sem.enumConst? prog.tags "deflateInit_" = none :=
      enumConst_prog_none h "deflateInit_" (by decide)
    have hproto_di := h.prog_fnProtos_deflateInit_
    have hspec_di := compress2ZSpecs_deflateInit hd
    dsimp only [vcVarCont, List.lookup]
    rw [hlu_di, henum_di, hproto_di]
    dsimp only [CTy.unqual]
    rw [hspec_di]
    refine ⟨hd.deflateInit_.sym_eq,
      by rw [hd.deflateInit_.retTy_eq]; rfl,
      by rw [hd.deflateInit_.paramTys_eq]; rfl,
      hd.deflateInit_.variadic_eq.symm, ?_⟩
    vc_unfold_to_loop; vc_unfold_to_loop
    -- String literal `"1.4.0.1-motley"`
    have hstr_sz : "1.4.0.1-motley".utf8ByteSize + 1 < ptrDiffLimit := by decide
    refine ⟨by rintro ⟨⟩, hstr_sz, fun verBid hle_ver baseVer => ?_⟩
    dsimp only
    vc_unfold_to_loop; vc_unfold_to_loop
    let m_ver := allocAt m_z3 verBid hle_ver ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global baseVer
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) hstr_sz (by decide) (Nat.mod_one _)
    obtain ⟨hro_ver, hcstr_ver⟩ := strLit_zlibVersion_post hle_ver hstr_sz (base := baseVer)
    have hlib_ver : LibGlobalsOk prog gEnv m0 os0 m_ver os :=
      libGlobalsOk_of_allocAt hle_ver hlib_z3
    have hs_ver : StructAt prog.tags m_ver streamBid 0 zStreamSchema true
        (((FieldVals.empty.set "zalloc" .null).set "zfree" .null).set "opaque" .null) :=
      hs_z3.of_roExt hro_ver
    have heff_ver : LocalEffect m_stk m_ver os os [] (fun b => b = streamBid ∨ b = dlb)
        (fun _ => False) (fun _ => False) :=
      localEffect_trans_mb heff_z3 (LocalEffect.of_roExt hro_ver)
        (fun _ _ h => by rcases h with h | h; exact h; cases h)
        (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h)
        (fun _ => by simp)
    -- Coerce arguments to `deflateInit_`
    let sszBv : BitVec 32 :=
      BitVec.ofInt 32 ((BitVec.ofNat 64 (sizeofTy prog.tags zStreamCTy)).toNat : Int)
    have hco_di : Sem.coerceCallArgs m_ver hd.deflateInit_.spec.paramTys hd.deflateInit_.spec.variadic
        [(.ptr streamBid 0, .ptr zStreamCTy), (.int .i32 level, .int .i32),
         (.ptr verBid 0, .ptr (.const_ (.int .i8))),
         (.int .i32 sszBv, .int .i32)] =
        some [.ptr streamBid 0, .int .i32 level, .ptr verBid 0,
              .int .i32 sszBv] := by
      rw [hd.deflateInit_.paramTys_eq, hd.deflateInit_.variadic_eq]
      unfold Sem.coerceCallArgs
      simp [Zlib.Deflate.deflateTU_fn_deflateInit_, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]
    have hco_di_match : ∀ (P : List Val → Prop),
        P [.ptr streamBid 0, .int .i32 level, .ptr verBid 0, .int .i32 sszBv] →
        (match Sem.coerceCallArgs m_ver hd.deflateInit_.spec.paramTys hd.deflateInit_.spec.variadic
            [(.ptr streamBid 0, .ptr zStreamCTy), (.int .i32 level, .int .i32),
             (.ptr verBid 0, .ptr (.const_ (.int .i8))),
             (.int .i32 sszBv, .int .i32)] with | some coerced => P coerced | none => False) :=
      fun P hP => by rw [hco_di]; exact hP
    apply hco_di_match
    -- Prove `DeflateInitPre`
    have hdi_pre : hd.deflateInit_.spec.pre m_ver os
        [.ptr streamBid 0, .int .i32 level, .ptr verBid 0,
         .int .i32 sszBv] := by
      rw [hd.deflateInit_.pre_eq]
      refine ⟨hlib_ver, .ptr streamBid 0, level, sszBv,
        .ptr verBid 0, rfl, Or.inr hcstr_ver, Or.inr ⟨streamBid, 0, rfl,
          structAt_to_typedCell_zStream hs_ver, hsb_fresh.1, hsb_fresh.2,
          ⟨.null, structAt_readField?_zStream hs_ver (fld := "zalloc")
            (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
              [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩)
            rfl (by simp [FieldVals.set]), Or.inl rfl⟩,
          ⟨.null, structAt_readField?_zStream hs_ver (fld := "zfree")
            (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
              [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
            rfl (by simp [FieldVals.set]), Or.inl rfl⟩⟩⟩
    refine ⟨hdi_pre, fun rv_di m_init os_init hdi_post => ?_⟩
    rw [hd.deflateInit_.post_eq] at hdi_post
    rcases hdi_post with ⟨⟨⟨hos_di, hlib_init, strm_p, lvl_p, ssz_p, ver_p, errInit,
      hargs_di, hret_di, _, hdi_cases⟩,
      strm_p2, mr_di, mb_di, alloc_di, hhead_di, heff_di_raw, hmut_di, halloc_di⟩, hdi_x⟩
    subst os_init; subst hret_di
    injection hargs_di with hsp _; subst hsp
    simp only [List.head?_cons, Option.some.injEq] at hhead_di; subst hhead_di
    vc_unfold_to_loop
    refine ⟨⟨errInit, rfl⟩, fun bv' hbv' => ?_⟩
    subst bv'
    -- `if (err != Z_OK) return err;`
    vc_unfold_to_loop; vc_unfold_to_loop
    vc_split
    · -- Case 1: `errInit ≠ 0` (`deflateInit_` failed → return `errInit`)
      intro herr_ne
      have hr_ne0 : errInit.toInt ≠ 0 := by
        intro hz
        exact herr_ne (by simp [hz])
      rcases hdi_cases with ⟨hr0, _⟩ | ⟨_, _, _, hno_leak⟩
      · exact False.elim (hr_ne0 hr0)
      · vc_unfold_to_loop; vc_unfold_to_loop
        -- No heap allocations on failure
        have heff_di_mb : LocalEffect m_ver m_init os os [] (fun b => b = streamBid)
            (fun _ => False) (fun _ => False) := by
          rcases heff_di_raw with ⟨hn, _, hp, hm, hfr, hal⟩
          refine ⟨hn, rfl, ?_, ?_, hfr, ?_⟩
          · intro b hs _ hne _
            exact hp b hs (fun ht => hne (by
              have := hmut_di b (Or.inl ht); simp [PtrBlock] at this; exact this.symm))
              (fun hm' => hne (by
                have := hmut_di b (Or.inr hm'); simp [PtrBlock] at this; exact this.symm)) id
          · intro b blk hb htm _
            have hbeq : b = streamBid := by
              rcases htm with ht | heq
              · exact False.elim (touchesBlock_nil b ht)
              · exact heq
            by_cases htm0 : TouchesBlock mr_di b ∨ mb_di b
            · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb htm0 id
              exact ⟨blk', hb', hmeta, fun h => False.elim (h hbeq)⟩
            · have hnot := not_or.mp htm0
              have heq := hp b (Option.isSome_iff_exists.mpr ⟨blk, hb⟩) hnot.1 hnot.2 id
              exact ⟨blk, heq.trans hb, BlockMetaEq.refl blk, fun h => False.elim (h hbeq)⟩
          · intro b blk hn_v hs_i
            obtain ⟨h1, h2, hk⟩ := hal b blk hn_v hs_i
            rcases hk with hro | ⟨_, hkh, _⟩
            · exact ⟨h1, h2, Or.inl hro⟩
            · exfalso
              rcases hno_leak b blk hs_i hkh with hs_v | hf
              · rw [hn_v] at hs_v; cases hs_v
              · exact hf
        have heff_stk_init : LocalEffect m_stk m_init os os [] (fun b => b = streamBid ∨ b = dlb)
            (fun _ => False) (fun _ => False) :=
          localEffect_trans_mb heff_ver heff_di_mb
            (fun _ _ h => by rcases h with h | h; exact h; exact Or.inl h)
            (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h) (fun _ => by simp)
        have heff_fin : LocalEffect m (m_init.freeStack [streamBid]) os os []
            (fun b => PtrBlock (.ptr dlb dloff) = some b ∨
              (∃ dlen, readU64? m (.ptr dlb dloff) = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b))
            (fun _ => False) (fun _ => False) :=
          (localEffect_drop_fresh_stack_block hle_sb hsb_next hsb_agree hsb_stk_kind heff_stk_init).mono
            (fun _ _ h => h) (fun _ h => h) (fun b hb => Or.inl (by simp [PtrBlock, hb])) (fun _ h => h)
        have hdl_eq_init : (m_init.freeStack [streamBid]).blocks dlb = m_dl0.blocks dlb := by
          rw [freeStack_blocks_not_mem _ _ (by simp [hdl_ne_sb])]
          have hdl_ver : m_ver.blocks dlb = m_dl0.blocks dlb := by
            have hlt : dlb < m_z3.nextBlock := by
              have hb_z3 : (m_z3.blocks dlb).isSome = true := by
                rw [hdl_eq_z3]; rcases hdl_tc_dl0 with ⟨_, _, _, hptr, hb, _⟩; cases hptr; simp [hb]
              rcases Option.isSome_iff_exists.mp hb_z3 with ⟨_, hbz⟩
              exact lt_nextBlock_of_some hbz
            exact (hro_ver.2.1 dlb hlt).trans hdl_eq_z3
          have hdl_i := heff_di_mb.2.2.1 dlb
            (by rw [hdl_ver]; rcases hdl_tc_dl0 with ⟨_, _, _, hptr, hb, _⟩; cases hptr; simp [hb])
            (touchesBlock_nil dlb) hdl_ne_sb id
          exact hdl_i.trans hdl_ver
        dsimp only [SymState.exitFn, List.map]
        refine ⟨rfl, libGlobalsOk_of_freeStack_fresh hlib_init hsb_fresh.1 hsb_fresh.2,
          dest, .ptr dlb dloff, source, sourceLen, level, errInit, rfl, rfl, heff_fin, ?_⟩
        intro dlb' dloff' _ hptr _
        injection hptr with h1 h2; subst h1; subst h2
        refine ⟨0, ?_⟩
        rw [readU64?_congr_block hdl_eq_init]
        exact readVal_u64_to_readU64? rfl hrd_dl0
    · -- Case 2: `errInit = 0` (`deflateInit_` succeeded!)
      intro herr_eq
      have hr0 : errInit.toInt = 0 := by
        by_cases h0 : errInit.toInt = 0
        · exact h0
        · exfalso; apply herr_eq; simp [h0]; decide
      rcases hdi_cases with ⟨_, _, _, dw, hst_eq, hsb_not_dw, hdw_fresh_ver, hdw_fresh_lib,
        hdw_inv_init, hacc_init, hgzhead_init, hwrap_init, _, _, _, _, hno_leak_init⟩ | ⟨hne, _⟩
      · injection hst_eq with hsb_eq hsoff_eq; subst hsb_eq; subst hsoff_eq
        have herr_zero : errInit = 0 := by
          have : BitVec.ofInt IntKind.i32.bits errInit.toInt = BitVec.ofInt IntKind.i32.bits 0 := by rw [hr0]
          simpa using this
        subst herr_zero
        -- Tighten `LocalEffect m_ver m_init` to `mb = (· = streamBid)`, `alloced = (· ∈ dw.ownedList)`
        have heff_di_ok : LocalEffect m_ver m_init os os [] (fun b => b = streamBid)
            (fun b => b ∈ dw.ownedList) (fun _ => False) := by
          rcases heff_di_raw with ⟨hn, _, hp, hm, hfr, hal⟩
          refine ⟨hn, rfl, ?_, ?_, hfr, ?_⟩
          · intro b hs _ hne _
            exact hp b hs (fun ht => hne (by
              have := hmut_di b (Or.inl ht); simp [PtrBlock] at this; exact this.symm))
              (fun hm' => hne (by
                have := hmut_di b (Or.inr hm'); simp [PtrBlock] at this; exact this.symm)) id
          · intro b blk hb htm _
            have hbeq : b = streamBid := by
              rcases htm with ht | heq
              · exact False.elim (touchesBlock_nil b ht)
              · exact heq
            by_cases htm0 : TouchesBlock mr_di b ∨ mb_di b
            · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb htm0 id
              exact ⟨blk', hb', hmeta, fun h => False.elim (h hbeq)⟩
            · have hnot := not_or.mp htm0
              have heq := hp b (Option.isSome_iff_exists.mpr ⟨blk, hb⟩) hnot.1 hnot.2 id
              exact ⟨blk, heq.trans hb, BlockMetaEq.refl blk, fun h => False.elim (h hbeq)⟩
          · intro b blk hn_v hs_i
            obtain ⟨h1, h2, hk⟩ := hal b blk hn_v hs_i
            rcases hk with hro | ⟨_, hkh, hph⟩
            · exact ⟨h1, h2, Or.inl hro⟩
            · rcases hno_leak_init b blk hs_i hkh with hs_v | hmem_dw
              · rw [hn_v] at hs_v; cases hs_v
              · exact ⟨h1, h2, Or.inr ⟨hmem_dw, hkh, hph⟩⟩
        have heff_stk_init : LocalEffect m_stk m_init os os [] (fun b => b = streamBid ∨ b = dlb)
            (fun b => b ∈ dw.ownedList) (fun _ => False) :=
          localEffect_trans_mb heff_ver heff_di_ok
            (fun _ _ h => by rcases h with h | h; exact h; exact Or.inl h)
            (fun _ h => by rcases h with ⟨h, _⟩ | h; exact False.elim h; exact h)
            (fun _ => by simp)
        -- `streamBid` is still a valid rw `z_stream_s` cell in `m_init`
        have hs_init_empty : StructAt prog.tags m_init streamBid 0 zStreamSchema true FieldVals.empty := by
          rcases hs_ver.cell with ⟨sblk, hsblk, hrw, hin, hal⟩
          obtain ⟨sblk', hsblk', hmeta, _⟩ := heff_di_ok.2.2.2.1 streamBid sblk hsblk (Or.inr rfl) id
          refine ⟨hokZ, ⟨sblk', hsblk', fun h => hmeta.2.2.1.symm ▸ hrw h, ?_, ?_⟩,
            fun _ _ _ hv => by simp at hv⟩
          · simpa [Mem.inBounds, hmeta.1] using hin
          · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal
        -- `stream.next_out = dest; stream.avail_out = 0; stream.next_in = (const Bytef *)source; stream.avail_in = 0;`
        have hdest_ne_u : dest ≠ .undef := by rcases hdest_ty with rfl | ⟨_, _, rfl⟩ <;> simp
        have hsrc_ne_u : source ≠ .undef := by rcases hsrc_ty with rfl | ⟨_, _, rfl⟩ <;> simp
        have hvt_dest : ValScalarTyped (.ptr bytefCTy) dest := by
          rcases hdest_ty with rfl | ⟨_, _, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨_, _, rfl⟩
        have hvt_src : ValScalarTyped (.ptr (.const_ bytefCTy)) source := by
          rcases hsrc_ty with rfl | ⟨_, _, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨_, _, rfl⟩
        have hvcCast_dest : ∀ (m_c : Mem) (K : Val → CTy → Prop), K dest (.ptr bytefCTy) →
            vcCast m_c (.ptr bytefCTy) dest K := by
          intro m_c K hk
          rcases hdest_ty with rfl | ⟨sb, soff, rfl⟩
          · rw [vcCast_null]; simpa [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?] using hk
          · rw [vcCast_ptr]; simpa [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?] using hk
        have hvcCast_src : ∀ (m_c : Mem) (K : Val → CTy → Prop), K source (.ptr (.const_ bytefCTy)) →
            vcCast m_c (.ptr (.const_ bytefCTy)) source K := by
          intro m_c K hk
          rcases hsrc_ty with rfl | ⟨sb, soff, rfl⟩
          · rw [vcCast_null]; simpa [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?] using hk
          · rw [vcCast_ptr]; simpa [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?] using hk
        -- `stream.next_out = dest;`
        vc_member_write
        vc_unfold_to_loop; vc_unfold_to_loop
        refine ⟨hdest_ne_u, ?_⟩
        refine StructAt.vc_write_match_by_mem hs_init_empty
          (fd := ⟨"next_out", 24, .ptr bytefCTy, 8, 8⟩)
          (by simp [zStreamSchema]) rfl rfl rfl (by rintro _ ⟨⟩) ?_
        vc_unfold_to_loop
        apply hvcCast_dest
        refine ⟨hvt_dest, fun m_p1 hwr_p1 hs_p1 hmut_p1 => ?_⟩
        -- `stream.avail_out = 0;`
        vc_member_write
        vc_unfold_to_loop
        refine StructAt.vc_write_match_by_mem hs_p1
          (fd := ⟨"avail_out", 32, uIntCTy, 4, 4⟩)
          (by simp [zStreamSchema]) rfl rfl rfl (by rintro _ ⟨⟩) ?_
        vc_unfold_to_loop
        refine ⟨⟨_, rfl⟩, fun m_p2 hwr_p2 hs_p2 hmut_p2 => ?_⟩
        -- `stream.next_in = (const Bytef *)source;`
        vc_member_write
        vc_unfold_to_loop; vc_unfold_to_loop
        refine ⟨hsrc_ne_u, ?_⟩
        apply hvcCast_src
        refine StructAt.vc_write_match_by_mem hs_p2
          (fd := ⟨"next_in", 0, .ptr (.const_ bytefCTy), 8, 8⟩)
          (by simp [zStreamSchema]) rfl rfl rfl (by rintro _ ⟨⟩) ?_
        vc_unfold_to_loop
        apply hvcCast_src
        refine ⟨hvt_src, fun m_p3 hwr_p3 hs_p3 hmut_p3 => ?_⟩
        -- `stream.avail_in = 0;`
        vc_member_write
        vc_unfold_to_loop
        refine StructAt.vc_write_match_by_mem hs_p3
          (fd := ⟨"avail_in", 8, uIntCTy, 4, 4⟩)
          (by simp [zStreamSchema]) rfl rfl rfl (by rintro _ ⟨⟩) ?_
        vc_unfold_to_loop
        refine ⟨⟨_, rfl⟩, fun m_p4 hwr_p4 hs_p4 hmut_p4 => ?_⟩
        -- Preserve `DeflateStateInv`, `StreamAccumulatorsInit`, `gzhead`, `wrap`, `LibGlobalsOk`, `LocalEffect` across `m_init → m_p4`
        have ⟨hdw_p1, hacc_p1, hgf_p1, hgi_p1⟩ := zStream_mut_preserves_deflate hmut_p1 hsb_not_dw
          (Or.inr ⟨by decide, by decide⟩) (structAt_to_typedCell_zStream hs_init_empty) hokZ hdw_inv_init hacc_init
        have ⟨hdw_p2, hacc_p2, hgf_p2, hgi_p2⟩ := zStream_mut_preserves_deflate hmut_p2 hsb_not_dw
          (Or.inr ⟨by decide, by decide⟩) (structAt_to_typedCell_zStream hs_p1) hokZ hdw_p1 hacc_p1
        have ⟨hdw_p3, hacc_p3, hgf_p3, hgi_p3⟩ := zStream_mut_preserves_deflate hmut_p3 hsb_not_dw
          (Or.inl (by decide)) (structAt_to_typedCell_zStream hs_p2) hokZ hdw_p2 hacc_p2
        have ⟨hdw_p4, hacc_p4, hgf_p4, hgi_p4⟩ := zStream_mut_preserves_deflate hmut_p4 hsb_not_dw
          (Or.inl (by decide)) (structAt_to_typedCell_zStream hs_p3) hokZ hdw_p3 hacc_p3
        have hgz_p4 : readField? prog.tags m_p4 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by
          rw [hgf_p4, hgf_p3, hgf_p2, hgf_p1]; exact hgzhead_init
        have hslk_init : DeflateRestSlack prog.tags m_init dw := by
          rcases hdi_x _ _ rfl rfl with ⟨_, _, _, dwx, _, _, _, hdwx, _, hslkx⟩ | ⟨hne', _⟩
          · rw [deflateStateInv_unique hdwx hdw_inv_init] at hslkx; exact hslkx
          · exact absurd hr0 hne'
        have hslk_p4 : DeflateRestSlack prog.tags m_p4 dw :=
          DeflateRestSlack.of_fields (fun fld _ =>
            (hgf_p4 fld).trans ((hgf_p3 fld).trans ((hgf_p2 fld).trans (hgf_p1 fld)))) hslk_init
        have hwrap_p4 : readIntField? prog.tags m_p4 (.ptr dw.stBid 0) "internal_state" "wrap" = some 1 := by
          rw [hgi_p4, hgi_p3, hgi_p2, hgi_p1]; exact hwrap_init
        have hlib_p4 : LibGlobalsOk prog gEnv m0 os0 m_p4 os :=
          libGlobalsOk_of_memMutRange
            (libGlobalsOk_of_memMutRange
              (libGlobalsOk_of_memMutRange
                (libGlobalsOk_of_memMutRange hlib_init hmut_p1 hsb_fresh.1 hsb_fresh.2)
                hmut_p2 hsb_fresh.1 hsb_fresh.2)
              hmut_p3 hsb_fresh.1 hsb_fresh.2)
            hmut_p4 hsb_fresh.1 hsb_fresh.2
        have hsb_some_init : (m_init.blocks streamBid).isSome = true := by
          rcases hs_init_empty.blk_some with ⟨_, hb⟩; simp [hb]
        have hsb_some_p1 : (m_p1.blocks streamBid).isSome = true := by
          rcases hs_p1.blk_some with ⟨_, hb⟩; simp [hb]
        have hsb_some_p2 : (m_p2.blocks streamBid).isSome = true := by
          rcases hs_p2.blk_some with ⟨_, hb⟩; simp [hb]
        have hsb_some_p3 : (m_p3.blocks streamBid).isSome = true := by
          rcases hs_p3.blk_some with ⟨_, hb⟩; simp [hb]
        have heff_init_p1 : LocalEffect m_init m_p1 os os [] (fun b => b = streamBid)
            (fun _ => False) (fun _ => False) :=
          localEffect_of_memMutRange_mb hmut_p1 hsb_some_init rfl
        have heff_init_p2 : LocalEffect m_init m_p2 os os [] (fun b => b = streamBid)
            (fun _ => False) (fun _ => False) :=
          localEffect_trans_mb heff_init_p1
            (localEffect_of_memMutRange_mb (mb := fun b => b = streamBid) hmut_p2 hsb_some_p1 rfl)
            (fun _ _ h => by rcases h with h | h <;> exact h)
            (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h) (fun _ => by simp)
        have heff_init_p3 : LocalEffect m_init m_p3 os os [] (fun b => b = streamBid)
            (fun _ => False) (fun _ => False) :=
          localEffect_trans_mb heff_init_p2
            (localEffect_of_memMutRange_mb (mb := fun b => b = streamBid) hmut_p3 hsb_some_p2 rfl)
            (fun _ _ h => by rcases h with h | h <;> exact h)
            (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h) (fun _ => by simp)
        have heff_init_p4 : LocalEffect m_init m_p4 os os [] (fun b => b = streamBid)
            (fun _ => False) (fun _ => False) :=
          localEffect_trans_mb heff_init_p3
            (localEffect_of_memMutRange_mb (mb := fun b => b = streamBid) hmut_p4 hsb_some_p3 rfl)
            (fun _ _ h => by rcases h with h | h <;> exact h)
            (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h) (fun _ => by simp)
        have heff_stk_p4 : LocalEffect m_stk m_p4 os os [] (fun b => b = streamBid ∨ b = dlb)
            (fun b => b ∈ dw.ownedList) (fun _ => False) :=
          localEffect_trans_mb heff_stk_init heff_init_p4
            (fun _ _ h => by rcases h with h | h; exact h; exact Or.inl h)
            (fun _ h => by rcases h with ⟨h, _⟩ | h; exact h; exact False.elim h) (fun _ => by simp)
        -- All `b ∈ dw.ownedList` were absent in `m_stk` (and `m_ver`), so disjoint from `dlb`, `db`, `srcb`
        have hdl_not_dw : dlb ∉ dw.ownedList := by
          intro hmem
          have hn_v := hdw_fresh_ver dlb hmem
          have hdl_v : m_ver.blocks dlb = m_dl0.blocks dlb := by
            have hlt : dlb < m_z3.nextBlock := by
              have hb_z3 : (m_z3.blocks dlb).isSome = true := by
                rw [hdl_eq_z3]; rcases hdl_tc_dl0 with ⟨_, _, _, hptr, hb, _⟩; cases hptr; simp [hb]
              rcases Option.isSome_iff_exists.mp hb_z3 with ⟨_, hbz⟩
              exact lt_nextBlock_of_some hbz
            exact (hro_ver.2.1 dlb hlt).trans hdl_eq_z3
          rw [hdl_v] at hn_v
          rcases hdl_tc_dl0 with ⟨_, _, _, hptr, hb, _⟩; cases hptr; rw [hb] at hn_v; cases hn_v
        have hdw_none_stk : ∀ b ∈ dw.ownedList, m_stk.blocks b = none := by
          intro b hb
          have hn_v := hdw_fresh_ver b hb
          cases hms : m_stk.blocks b with
          | none => rfl
          | some blk =>
            exfalso
            by_cases htm : b = streamBid ∨ b = dlb
            · obtain ⟨_, hbv, _⟩ := heff_ver.2.2.2.1 b blk hms (Or.inr htm) id
              rw [hbv] at hn_v; cases hn_v
            · have hnot := not_or.mp htm
              have heqv := heff_ver.2.2.1 b (by simp [hms]) (touchesBlock_nil b) htm id
              rw [heqv, hms] at hn_v; cases hn_v
        -- Helper: any block existing in `m_dl0` other than `streamBid` is unchanged in `m_p4` and `∉ dw.ownedList`
        have hdl0_eq_p4 : ∀ b, (m_dl0.blocks b).isSome = true → b ≠ streamBid →
            b ∉ dw.ownedList ∧ m_p4.blocks b = m_dl0.blocks b := by
          intro b hms hne_sb
          have hz3_b : m_z3.blocks b = m_dl0.blocks b := by
            rw [hmut_z3.2.1 b hne_sb, hmut_z2.2.1 b hne_sb, hmut_z1.2.1 b hne_sb]
          have hlt_v : b < m_z3.nextBlock := by
            have hb_z3 : (m_z3.blocks b).isSome = true := by rw [hz3_b]; exact hms
            rcases Option.isSome_iff_exists.mp hb_z3 with ⟨_, hbz⟩
            exact lt_nextBlock_of_some hbz
          have hv_b : m_ver.blocks b = m_dl0.blocks b := (hro_ver.2.1 b hlt_v).trans hz3_b
          have hnot_dw : b ∉ dw.ownedList := fun hmem => by
            have hn_v := hdw_fresh_ver b hmem
            rw [hv_b] at hn_v
            cases hm : m_dl0.blocks b <;> simp [hm] at hn_v hms
          have hi_b : m_init.blocks b = m_ver.blocks b :=
            heff_di_ok.2.2.1 b (by rw [hv_b]; exact hms) (touchesBlock_nil b) hne_sb id
          have hp4_b : m_p4.blocks b = m_init.blocks b :=
            heff_init_p4.2.2.1 b (by rw [hi_b, hv_b]; exact hms) (touchesBlock_nil b) hne_sb id
          exact ⟨hnot_dw, hp4_b.trans (hi_b.trans hv_b)⟩
        have hdl_tc_p4 : TypedCell prog.tags m_p4 (.ptr dlb dloff) (.int .u64) := by
          have hdl_v : m_ver.blocks dlb = m_dl0.blocks dlb := by
            have hlt : dlb < m_z3.nextBlock := by
              have hb_z3 : (m_z3.blocks dlb).isSome = true := by
                rw [hdl_eq_z3]; rcases hdl_tc_dl0 with ⟨_, _, _, hptr, hb, _⟩; cases hptr; simp [hb]
              rcases Option.isSome_iff_exists.mp hb_z3 with ⟨_, hbz⟩
              exact lt_nextBlock_of_some hbz
            exact (hro_ver.2.1 dlb hlt).trans hdl_eq_z3
          have hdl_i := heff_di_ok.2.2.1 dlb
            (by rw [hdl_v]; rcases hdl_tc_dl0 with ⟨_, _, _, hptr, hb, _⟩; cases hptr; simp [hb])
            (touchesBlock_nil dlb) hdl_ne_sb id
          have hdl_p4 := heff_init_p4.2.2.1 dlb
            (by rw [hdl_i, hdl_v]; rcases hdl_tc_dl0 with ⟨_, _, _, hptr, hb, _⟩; cases hptr; simp [hb])
            (touchesBlock_nil dlb) hdl_ne_sb id
          exact typedCell_of_blocks_eq hdl_tc_dl0 (hdl_p4.trans (hdl_i.trans hdl_v))
        have hs_p4_clean : StructAt prog.tags m_p4 streamBid 0 zStreamSchema true
            (FieldVals.ofList [("next_in", source), ("avail_in", .int .u32 0),
              ("next_out", dest), ("avail_out", .int .u32 0)]) := by
          refine hs_p4.congr_vals (fun f v hmem hv => ?_)
          simp only [FieldVals.ofList, list_lookup_cons, list_lookup_nil] at hv
          simp only [zStreamSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte] at hv
          · cases hv; rfl
          · cases hv; rfl
          · cases hv
          · cases hv; rfl
          · cases hv; rfl
          all_goals cases hv
        -- `do { ... } while (err == Z_OK);`
        obtain ⟨dlenU64, hdlenU64⟩ : ∃ x : BitVec IntKind.u64.bits, x = dlenBv := ⟨dlenBv, rfl⟩
        obtain ⟨srcLenU64, hsrcLenU64⟩ : ∃ x : BitVec IntKind.u64.bits, x = sourceLen := ⟨sourceLen, rfl⟩
        obtain ⟨lvlI32, hlvlI32⟩ : ∃ x : BitVec IntKind.i32.bits, x = level := ⟨level, rfl⟩
        let s_loop0 : SymState :=
          { regs := compress2ZRegs dlenU64 0 lvlI32 srcLenU64 source (.ptr dlb dloff) dest
            stack := [("stream", streamBid, zStreamCTy)]
            mem := m_p4
            os := os }
        have hs_to_loop0 : ∀ {s : SymState} {k} {st}, s = s_loop0 →
            vcStmtGen true prog Zlib.Spec.zlibPointerConfig specs.toContracts
              (prog.fnStatics "compress2_z" ++ prog.globalEnv) (.int .i32) k s_loop0 st →
            vcStmtGen true prog Zlib.Spec.zlibPointerConfig specs.toContracts
              (prog.fnStatics "compress2_z" ++ prog.globalEnv) (.int .i32) k s st :=
          fun heq h => heq ▸ h
        refine hs_to_loop0 (by simp only [s_loop0, compress2ZRegs, hdlenU64, hsrcLenU64, hlvlI32]; rfl) ?_
        refine vcStmtGen_mono
          (k1 := { normal := fun s3 =>
                     compress2ZLoopInv prog gEnv m0 os0 s_loop0 (compress2ZMeas prog.tags s3) s3,
                   onBreak := fun _ => False,
                   onContinue := fun _ => False,
                   onReturn := fun rv m' os' => Compress2ZPost prog gEnv m0 os0 m os
                     [dest, .ptr dlb dloff, source, .int .u64 srcLenU64, .int .i32 lvlI32] rv m' os',
                   onGoto := fun _ _ => False }) ?_ ?_
        · -- Post-loop continuation: `*destLen = (z_size_t)(stream.next_out - dest); deflateEnd(&stream); return ...;`
          refine ⟨fun s_end hloop_end => ?_, fun _ hf => False.elim hf,
            fun _ hf => False.elim hf,
            fun _ _ _ hr => by rw [hsrcLenU64, hlvlI32] at hr; exact hr,
            fun _ _ hf => False.elim hf⟩
          rcases hloop_end with ⟨hos_end, hstk_end, sb', dw', dest', dlb', dloff', left0',
            source', srcLen0', level', leftEnd, srcLenEnd, errEnd, writtenEnd, avOutEnd,
            consumedEnd, avInEnd, nextInEnd, nextOutEnd, wrapEnd,
            hstk0_eq, hregs0_eq, hregs_end, hlib_end, htc_sb_end, hdw_end, hdw0',
            _, _, _, _, hsb_not_dw', hdw_fresh_lib', _, _,
            hdl_ne_sb', hdl_not_dw', htc_dl_0, hdl_m0', hdl_err',
            hs_end, _, hw_sum_end, hdest_end, _, _, heff_loop, _⟩
          -- Identify all loop-invariant variables with the outer context via `s_loop0`
          simp only [s_loop0, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hstk0_eq hregs0_eq
          subst sb'
          rcases hregs0_eq with ⟨hleft0_v, hlvl_v, hsl0_v, hsrc_v, hdl_v, hdest_v⟩
          cases hleft0_v; cases hlvl_v; cases hsl0_v
          subst source'; subst dest'
          injection hdl_v with hdlb_eq hdloff_eq; subst dlb'; subst dloff'
          have hdw_eq : dw' = dw := deflateStateInv_unique hdw0' hdw_p4
          subst dw'
          -- Re-align `s_end`
          cases s_end with | mk sregs sstk smem sos =>
          dsimp only at hos_end hstk_end hregs_end hlib_end htc_sb_end hdw_end hs_end heff_loop
          subst sos; subst sstk; subst sregs
          have hpost_mono : ∀ {ss : List AnnStmt} {s : SymState},
              vcStmtListGen true prog Zlib.Spec.zlibPointerConfig specs.toContracts
                (prog.fnStatics "compress2_z" ++ prog.globalEnv) (.int .i32)
                { normal := fun s' => Compress2ZPost prog gEnv m0 os0 m os
                    [dest, .ptr dlb dloff, source, .int .u64 srcLenU64, .int .i32 lvlI32] .undef
                    (s'.exitBlock 5 0).exitFn (s'.exitBlock 5 0).os,
                  onBreak := fun _ => False, onContinue := fun _ => False,
                  onReturn := fun rv m' os' => Compress2ZPost prog gEnv m0 os0 m os
                    [dest, .ptr dlb dloff, source, .int .u64 srcLenU64, .int .i32 lvlI32] rv m' os',
                  onGoto := fun _ _ => False } s ss →
              vcStmtListGen true prog Zlib.Spec.zlibPointerConfig specs.toContracts
                (prog.fnStatics "compress2_z" ++ prog.globalEnv) (.int .i32)
                { normal := fun s' => Compress2ZPost prog gEnv m0 os0 m os
                    [dest, .ptr dlb dloff, source, .int .u64 sourceLen, .int .i32 level] .undef
                    (s'.exitBlock 5 0).exitFn (s'.exitBlock 5 0).os,
                  onBreak := fun _ => False, onContinue := fun _ => False,
                  onReturn := fun rv m' os' => Compress2ZPost prog gEnv m0 os0 m os
                    [dest, .ptr dlb dloff, source, .int .u64 sourceLen, .int .i32 level] rv m' os',
                  onGoto := fun _ _ => False } s ss :=
            fun h => by rw [← hsrcLenU64, ← hlvlI32]; exact h
          refine hpost_mono ?_
          dsimp only [s_loop0]
          -- `*destLen = (z_size_t)(stream.next_out - dest);`
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
          vc_unfold_to_loop; vc_unfold_to_loop
          vc_member_read
          vc_unfold_to_loop; vc_unfold_to_loop
          refine ⟨hdest_ne_u, ?_⟩
          -- Compute `stream.next_out - dest`
          have hdiff_ex : ∃ dv : BitVec IntKind.i64.bits,
              Sem.evalPtrDiff Zlib.Spec.zlibPointerConfig prog.tags smem nextOutEnd dest bytefCTy =
                some (.int .i64 dv) := by
            rcases hdest_end with ⟨rfl, _, rfl⟩ | ⟨db, doff, rfl, hdb_ne_sb, hdb_not_dw, hcase⟩
            · exact ⟨0, evalPtrDiff_bytef_null⟩
            · rcases hcase with ⟨h0, hrd0, rfl⟩ | ⟨hpos, hwr0, rfl⟩
              · rcases hrd0 with ⟨_, _, dblk, hptr, hdb_m, hin0, _⟩
                cases hptr
                have hdb_eq : smem.blocks db = m_p4.blocks db :=
                  heff_loop.2.2.1 db (Option.isSome_iff_exists.mpr ⟨dblk, hdb_m⟩) (touchesBlock_nil db)
                    (by rintro (h | h | ⟨hp, _⟩); exact hdb_ne_sb h; exact hdb_not_dw h; omega) id
                have hin0' := inBounds_iff.mp hin0
                have hdiff0 := evalPtrDiff_bytef_ptr (tags := prog.tags) (written := 0)
                  (hdb_eq.trans hdb_m) hin0'.1 (by omega)
                have hoff0 : Int64.ofInt (doff.toInt + (0 : Nat)) = doff := by
                  simp
                rw [hoff0] at hdiff0
                exact ⟨BitVec.ofInt IntKind.i64.bits 0, hdiff0⟩
              · rcases hwr0 with ⟨_, _, dblk, hptr, hdb_m, _, hin0⟩
                cases hptr
                obtain ⟨dblk', hdb_end, hmeta, _⟩ := heff_loop.2.2.2.1 db dblk hdb_m
                  (Or.inr (Or.inr (Or.inr ⟨hpos, rfl⟩))) id
                have hin0' := inBounds_iff.mp hin0
                exact ⟨BitVec.ofInt IntKind.i64.bits writtenEnd, evalPtrDiff_bytef_ptr (tags := prog.tags)
                  hdb_end hin0'.1 (by rw [hmeta.1]; omega)⟩
          rcases hdiff_ex with ⟨diffBv, hdiff_eq⟩
          refine vcBinary_ptr_sub_bytef hdiff_eq ?_
          vc_unfold_to_loop
          -- Write `(z_size_t)diffBv` to `*destLen`
          have hdl_tc_end : TypedCell prog.tags smem (.ptr dlb dloff) (.int .u64) :=
            typedCell_of_localEffect_noFree htc_dl_0 heff_loop
          obtain ⟨m_dl1, hwr_dl1, hrd_dl1, hdl_tc_dl1, hmut_dl1⟩ :=
            writeVal_u64_of_typedCell (tags := prog.tags) (ty := zSizeTCTy)
              (bv := BitVec.ofInt IntKind.u64.bits diffBv.toInt) rfl rfl hdl_tc_end
          have hdl_blk_end : ∃ blk, smem.blocks dlb = some blk := by
            rcases hdl_tc_end with ⟨_, _, blk, hptr, hb, _⟩; cases hptr; exact ⟨blk, hb⟩
          unfold vcAssignPlaceFinish; dsimp only
          refine ⟨hdl_blk_end, by rintro _ ⟨⟩, ?_⟩
          vc_unfold_to_loop
          refine ⟨⟨_, rfl⟩, ?_⟩
          have hwr_dl1_match : ∀ (P : Mem → Prop), P m_dl1 →
              (match Sem.writeVal smem dlb dloff zSizeTCTy (.int .u64 (BitVec.ofInt IntKind.u64.bits diffBv.toInt)) with
               | some m' => P m' | none => False) :=
            fun P hP => by rw [hwr_dl1]; exact hP
          apply hwr_dl1_match
          have hdl_some_end : (smem.blocks dlb).isSome = true := by
            rcases hdl_tc_end with ⟨_, _, _, hptr, hb, _⟩; cases hptr; simp [hb]
          have hlib_dl1 : LibGlobalsOk prog gEnv m0 os0 m_dl1 os :=
            libGlobalsOk_of_memMutRange hlib_end hmut_dl1 hdl_m0' hdl_err'
          have htc_sb_dl1 : TypedCell prog.tags m_dl1 (.ptr streamBid 0) (.structTy "z_stream_s") :=
            typedCell_of_blocks_eq htc_sb_end (hmut_dl1.2.1 streamBid (Ne.symm hdl_ne_sb'))
          have hdw_dl1 : DeflateStateInv prog.tags gEnv m_dl1 (.ptr streamBid 0) dw := by
            have hsb_eq := hmut_dl1.2.1 streamBid (Ne.symm hdl_ne_sb')
            exact hdw_end.congr_blocks
              (fun b hb => hmut_dl1.2.1 b (fun heq => hdl_not_dw' (heq ▸ hb)))
              ⟨readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
               readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
               readField?_congr_block prog.tags hsb_eq⟩
          -- `deflateEnd(&stream);`
          have hlu_de : (prog.fnStatics "compress2_z" ++ prog.globalEnv).lookup "deflateEnd" = none :=
            baseEnv_lookup_none h h.prog_fnStatics_compress2_z (by decide)
          have henum_de : Sem.enumConst? prog.tags "deflateEnd" = none :=
            enumConst_prog_none h "deflateEnd" (by decide)
          have hproto_de := h.prog_fnProtos_deflateEnd
          have hspec_de := compress2ZSpecs_deflateEnd hd
          dsimp only [vcVarCont, List.lookup]
          rw [hlu_de, henum_de, hproto_de]
          dsimp only [CTy.unqual]
          rw [hspec_de]
          refine ⟨hd.deflateEnd.sym_eq,
            by rw [hd.deflateEnd.retTy_eq]; rfl,
            by rw [hd.deflateEnd.paramTys_eq]; rfl,
            hd.deflateEnd.variadic_eq.symm, ?_⟩
          vc_unfold_to_loop
          have hco_de : Sem.coerceCallArgs m_dl1 hd.deflateEnd.spec.paramTys hd.deflateEnd.spec.variadic
              [(.ptr streamBid 0, .ptr zStreamCTy)] = some [.ptr streamBid 0] := by
            rw [hd.deflateEnd.paramTys_eq, hd.deflateEnd.variadic_eq]
            unfold Sem.coerceCallArgs
            simp [Zlib.Deflate.deflateTU_fn_deflateEnd, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
          have hco_de_match : ∀ (P : List Val → Prop), P [.ptr streamBid 0] →
              (match Sem.coerceCallArgs m_dl1 hd.deflateEnd.spec.paramTys hd.deflateEnd.spec.variadic
                  [(.ptr streamBid 0, .ptr zStreamCTy)] with | some coerced => P coerced | none => False) :=
            fun P hP => by rw [hco_de]; exact hP
          apply hco_de_match
          have hde_pre : hd.deflateEnd.spec.pre m_dl1 os [.ptr streamBid 0] := by
            rw [hd.deflateEnd.pre_eq]
            exact Or.inr ⟨hlib_dl1, .ptr streamBid 0, streamBid, 0, dw, rfl, rfl, htc_sb_dl1, hdw_dl1,
              hsb_not_dw', hdw_fresh_lib'⟩
          refine ⟨hde_pre, fun rv_de m_end os_end hde_post => ?_⟩
          rw [hd.deflateEnd.post_eq] at hde_post
          rcases hde_post with ⟨hnull_de, _⟩ | ⟨⟨hos_de, hlib_end2, _⟩, sb2, soff2, dw2, hargs_de, hdw2_inv, heff_de_raw⟩
          · exact absurd hnull_de (by simp)
          subst os_end
          injection hargs_de with hptr_de _; injection hptr_de with hsb2 hsoff2; subst sb2; subst soff2
          have hdw2_eq : dw2 = dw := deflateStateInv_unique hdw2_inv hdw_dl1
          subst dw2
          -- Compose `m_stk → m_p4 → smem → m_dl1 → m_end` so `alloced` and `freed` cancel!
          have heff_stk_loop : LocalEffect m_stk smem os os []
              (fun b => b = streamBid ∨ b = dlb ∨ (dlenU64.toNat > 0 ∧ PtrBlock dest = some b))
              (fun b => b ∈ dw.ownedList) (fun _ => False) :=
            localEffect_trans_mb heff_stk_p4 heff_loop
              (fun b hs h => by
                rcases h with (h | h) | (h | h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · rw [hdw_none_stk b h] at hs; cases hs
                · exact Or.inr (Or.inr h))
              (fun _ h => by rcases h with ⟨h, _⟩ | h; exact h; exact False.elim h)
              (fun _ => by simp)
          have heff_stk_dl1 : LocalEffect m_stk m_dl1 os os []
              (fun b => b = streamBid ∨ b = dlb ∨ (dlenU64.toNat > 0 ∧ PtrBlock dest = some b))
              (fun b => b ∈ dw.ownedList) (fun _ => False) :=
            localEffect_trans_mb heff_stk_loop
              (localEffect_of_memMutRange_mb
                (mb := fun b => b = streamBid ∨ b = dlb ∨ (dlenU64.toNat > 0 ∧ PtrBlock dest = some b))
                hmut_dl1 hdl_some_end (Or.inr (Or.inl rfl)))
              (fun _ _ h => by rcases h with h | h <;> exact h)
              (fun _ h => by rcases h with ⟨h, _⟩ | h; exact h; exact False.elim h)
              (fun _ => by simp)
          have heff_de_mb : LocalEffect m_dl1 m_end os os [] (fun b => b = streamBid)
              (fun _ => False) (fun b => b ∈ dw.ownedList) :=
            localEffect_to_mb_only heff_de_raw
              (fun b hb => by
                rcases hb with ⟨r, hr, hrb⟩ | hf
                · simp only [List.mem_singleton] at hr; subst hr; exact hrb.symm
                · cases hf)
              (fun _ hf => hf)
          have heff_stk_end : LocalEffect m_stk m_end os os []
              (fun b => b = streamBid ∨ b = dlb ∨ (dlenU64.toNat > 0 ∧ PtrBlock dest = some b))
              (fun _ => False) (fun _ => False) :=
            localEffect_trans_mb heff_stk_dl1 heff_de_mb
              (fun _ _ h => by rcases h with h | h; exact h; exact Or.inl h)
              (fun _ h => by rcases h with ⟨ha, hnf⟩ | ha; exact False.elim (hnf ha); exact ha)
              (fun b => by
                constructor
                · intro hf; exact False.elim hf
                · rintro (hf | ⟨hdw_m, hstk_s⟩)
                  · exact hf
                  · rw [hdw_none_stk b hdw_m] at hstk_s; cases hstk_s)
          have heff_fin : LocalEffect m (m_end.freeStack [streamBid]) os os []
              (fun b => PtrBlock (.ptr dlb dloff) = some b ∨
                (∃ dlen, readU64? m (.ptr dlb dloff) = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b))
              (fun _ => False) (fun _ => False) :=
            (localEffect_drop_fresh_stack_block hle_sb hsb_next hsb_agree hsb_stk_kind heff_stk_end).mono
              (fun _ _ h => h) (fun _ h => h)
              (fun b hb => by
                rcases hb with rfl | ⟨hpos, hpd⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨dlenU64.toNat, hdlenU64 ▸ hdl_rd_m, hpos, hpd⟩)
              (fun _ h => h)
          have hdl_eq_fin : (m_end.freeStack [streamBid]).blocks dlb = m_dl1.blocks dlb := by
            rw [freeStack_blocks_not_mem _ _ (by simp [hdl_ne_sb'])]
            exact heff_de_mb.2.2.1 dlb
              (by rcases hdl_tc_dl1 with ⟨_, _, _, hptr, hb, _⟩; cases hptr; simp [hb])
              (touchesBlock_nil dlb) hdl_ne_sb' hdl_not_dw'
          have hpost_ret : ∀ r : BitVec IntKind.i32.bits,
              Compress2ZPost prog gEnv m0 os0 m os
                [dest, .ptr dlb dloff, source, .int .u64 srcLenU64, .int .i32 lvlI32]
                (.int .i32 r) (m_end.freeStack [streamBid]) os := fun r =>
            ⟨rfl, libGlobalsOk_of_freeStack_fresh hlib_end2 hsb_fresh.1 hsb_fresh.2,
             dest, .ptr dlb dloff, source, srcLenU64, lvlI32, r, rfl, rfl, heff_fin,
             fun dlb2 dloff2 _ hptr _ => by
               injection hptr with h1 h2; subst h1; subst h2
               refine ⟨(BitVec.ofInt IntKind.u64.bits diffBv.toInt).toNat, ?_⟩
               rw [readU64?_congr_block hdl_eq_fin]
               exact readVal_u64_to_readU64? rfl hrd_dl1⟩
          -- `return err == Z_STREAM_END ? Z_OK : err;`
          vc_unfold_to_loop
          vc_split
          · intro _; vc_unfold_to_loop; dsimp only [SymState.exitFn, List.map]; exact hpost_ret 0
          · intro _; vc_unfold_to_loop; vc_unfold_to_loop; dsimp only [SymState.exitFn, List.map]; exact hpost_ret errEnd
        · -- `do { ... } while (err == Z_OK);` proof via `vcStmt_doWhileLoop_intro`
          refine vcStmt_doWhileLoop_intro ?_ ?_
          · -- Loop entry invariant (`s1 = s_loop0`)
            have hmeas0 : compress2ZMeas prog.tags s_loop0 = dlenU64.toNat + 0 + srcLenU64.toNat + 0 := by
              unfold compress2ZMeas regU64Nat stkStreamU32Nat
              simp only [s_loop0, compress2ZRegs, RegEnv.lookup_cons, list_lookup_cons,
                string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
                Bool.false_eq_true, ↓reduceIte]
              have hao0 := structAt_readNatField?_u32 hs_p4_clean (fld := "avail_out")
                (fd := ⟨"avail_out", 32, uIntCTy, 4, 4⟩) rfl rfl
              have hai0 := structAt_readNatField?_u32 hs_p4_clean (fld := "avail_in")
                (fd := ⟨"avail_in", 8, uIntCTy, 4, 4⟩) rfl rfl
              rw [hao0, hai0]
              rfl
            refine ⟨rfl, rfl, streamBid, dw, dest, dlb, dloff, dlenU64, source, srcLenU64, lvlI32,
              dlenU64, srcLenU64, 0, 0, 0, 0, 0, source, dest, 1,
              rfl, rfl, rfl, hlib_p4, structAt_to_typedCell_zStream hs_p4_clean, hdw_p4, hdw_p4,
              hacc_p4, hgz_p4, hwrap_p4, by decide, hsb_not_dw, hdw_fresh_lib, hsb_fresh.1, hsb_fresh.2,
              hdl_ne_sb, hdl_not_dw, hdl_tc_p4, hdl_m0, hdl_err, hs_p4_clean, hmeas0, by simp, ?_,
              by simp, ?_,
              (LocalEffect.refl m_p4 os).mono (fun _ _ h => h) (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h),
              hslk_p4⟩
            · rw [hdlenU64]
              rcases hdest_ok with ⟨rfl, hd0⟩ | ⟨db, doff, rfl, _, hcase⟩
              · exact Or.inl ⟨rfl, hd0, rfl⟩
              · rcases hcase with ⟨hd0, hrd0⟩ | ⟨hdpos, hwr0, _, _⟩
                · rcases hrd0 with ⟨_, _, dblk, hptr, hdb_m, hin0, hby0⟩
                  cases hptr
                  have hdb_ne_sb : db ≠ streamBid :=
                    Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdb_m) hle_sb)
                  have hdb_stk : m_stk.blocks db = some dblk := (hsb_agree db hdb_ne_sb).trans hdb_m
                  have hdb_dl0 : ∃ dblk', m_dl0.blocks db = some dblk' ∧ dblk'.size = dblk.size := by
                    by_cases hbe : db = dlb
                    · subst hbe
                      obtain ⟨dblk', hb', hmeta, _⟩ := hmut_dl0.2.2 dblk hdb_stk
                      exact ⟨dblk', hb', hmeta.1⟩
                    · exact ⟨dblk, (hmut_dl0.2.1 db hbe).trans hdb_stk, rfl⟩
                  obtain ⟨dblk', hdb_dl0_eq, hsz_eq⟩ := hdb_dl0
                  obtain ⟨hdb_not_dw, hdb_eq⟩ := hdl0_eq_p4 db (by simp [hdb_dl0_eq]) hdb_ne_sb
                  exact Or.inr ⟨db, doff, rfl, hdb_ne_sb, hdb_not_dw,
                    Or.inl ⟨hd0, ⟨db, doff, dblk', rfl, hdb_eq.trans hdb_dl0_eq,
                      by simpa [Mem.inBounds, hsz_eq] using hin0, fun _ h => absurd h (Nat.not_lt_zero _)⟩, rfl⟩⟩
                · rcases hwr0 with ⟨_, _, dblk, hptr, hdb_m, hp0, hin0⟩
                  cases hptr
                  have hdb_ne_sb : db ≠ streamBid :=
                    Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdb_m) hle_sb)
                  have hdb_stk : m_stk.blocks db = some dblk := (hsb_agree db hdb_ne_sb).trans hdb_m
                  have hwr_dl0 : Writable m_dl0 (.ptr db doff) dlenBv.toNat :=
                    writable_of_memMutRange_any ⟨db, doff, dblk, rfl, hdb_stk, hp0, hin0⟩ hmut_dl0
                  obtain ⟨_, _, dblk', hptr', hdb_dl0_eq, hp', hin'⟩ := hwr_dl0
                  cases hptr'
                  obtain ⟨hdb_not_dw, hdb_eq⟩ := hdl0_eq_p4 db (by simp [hdb_dl0_eq]) hdb_ne_sb
                  exact Or.inr ⟨db, doff, rfl, hdb_ne_sb, hdb_not_dw,
                    Or.inr ⟨hdpos, ⟨db, doff, dblk', rfl, hdb_eq.trans hdb_dl0_eq, hp', hin'⟩,
                      by simp⟩⟩
            · rw [hsrcLenU64]
              rcases hsrc_ok with hs0 | ⟨srcb, srcoff, rfl, hrd_s, hsep_sd⟩
              · exact Or.inl hs0
              · rcases hrd_s with ⟨_, _, sblk, hptr, hsb_m, hin_s, hby_s⟩
                cases hptr
                have hsrc_ne_sb : srcb ≠ streamBid :=
                  Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hsb_m) hle_sb)
                have hsb_stk : m_stk.blocks srcb = some sblk := (hsb_agree srcb hsrc_ne_sb).trans hsb_m
                have hrd_dl0 : Readable m_dl0 (.ptr srcb srcoff) sourceLen.toNat := by
                  have hs0_in : 0 ≤ srcoff.toInt := (inBounds_iff.mp hin_s).1
                  have hdl0_in : 0 ≤ dloff.toInt := by
                    rcases hdl_tc_dl0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
                  refine readable_of_memMutRange_separated ⟨srcb, srcoff, sblk, rfl, hsb_stk, hin_s, hby_s⟩ hmut_dl0 ?_
                  rcases hsep_sd with h1 | h2 | hne | h12 | h21
                  · exact Or.inr (Or.inl h1)
                  · omega
                  · exact Or.inl hne
                  · exact Or.inr (Or.inr (Or.inl (by omega)))
                  · exact Or.inr (Or.inr (Or.inr (by omega)))
                obtain ⟨_, _, sblk', hptr', hsb_dl0_eq, hin_s', hby_s'⟩ := hrd_dl0
                cases hptr'
                obtain ⟨hsrc_not_dw, hsrc_eq⟩ := hdl0_eq_p4 srcb (by simp [hsb_dl0_eq]) hsrc_ne_sb
                exact Or.inr ⟨srcb, srcoff, rfl, hsrc_ne_sb, hsrc_not_dw,
                  hdlenU64 ▸ hsep_ds_g,
                  ⟨srcb, srcoff, sblk', rfl, hsrc_eq.trans hsb_dl0_eq, hin_s', hby_s'⟩,
                  by simp⟩
          · -- Loop step: arbitrary `n, s1` satisfying `compress2ZLoopInv`
            intro n s1 hinv1
            rcases hinv1 with ⟨hos1, hstk1, sb1, dw1, dest1, dlb1, dloff1, left0,
              source1, srcLen0, lvl1, leftCur, srcLenCur, errCur,
              written, avOut, consumed, avIn, nextIn, nextOut, wrapCur,
              hstk0_eq, hregs0_eq, hregs1_eq, hlib1, htc_sb1, hdw1, hdw0, hacc1, hgz1, hwrap1,
              hwrap_ne, hsb_not_dw1, hdw_fresh1, hsb_m0_1, hsb_err1,
              hdl_ne_sb1, hdl_not_dw1, htc_dl0, hdl_m0_1, hdl_err1,
              hs1, hn_eq, hw_sum, hdest1, hc_sum, hsrc1, heff1, hslk1⟩
            cases s1 with | mk r1 st1 m1 os1 =>
            rw [hstk0_eq] at hstk1
            dsimp only at hos1 hstk1 hregs1_eq hlib1 htc_sb1 hdw1 hacc1 hgz1 hwrap1 hs1 heff1
            subst os1; subst st1; subst r1
            -- Enter loop body `.block [if_out, if_in, call_deflate]`
            rw [vcStmtGen_block_cons_mk]
            -- Split `[if_out] ++ [if_in, call_deflate]` at `J_out`
            let J_out : SymState → Prop := fun s =>
              s.os = s_loop0.os ∧ s.stack = [("stream", sb1, zStreamCTy)] ∧
              ∃ (left1 : BitVec IntKind.u64.bits) (avOut1 : BitVec IntKind.u32.bits),
                s.regs = compress2ZRegs left1 errCur lvl1 srcLenCur source1 (.ptr dlb1 dloff1) dest1 ∧
                LibGlobalsOk prog gEnv m0 os0 s.mem s.os ∧
                TypedCell prog.tags s.mem (.ptr sb1 0) (.structTy "z_stream_s") ∧
                DeflateStateInv prog.tags gEnv s.mem (.ptr sb1 0) dw1 ∧
                StreamAccumulatorsInit prog.tags s.mem (.ptr sb1 0) ∧
                readField? prog.tags s.mem (.ptr dw1.stBid 0) "internal_state" "gzhead" = some .null ∧
                readIntField? prog.tags s.mem (.ptr dw1.stBid 0) "internal_state" "wrap" = some wrapCur ∧
                StructAt prog.tags s.mem sb1 0 zStreamSchema true
                  (FieldVals.ofList [("next_in", nextIn), ("avail_in", .int .u32 avIn),
                    ("next_out", nextOut), ("avail_out", .int .u32 avOut1)]) ∧
                left1.toNat + avOut1.toNat = leftCur.toNat + avOut.toNat ∧
                written + avOut1.toNat + left1.toNat = left0.toNat ∧
                LocalEffect s_loop0.mem s.mem s_loop0.os s.os []
                  (fun b => b = sb1 ∨ b ∈ dw1.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest1 = some b))
                  (fun _ => False) (fun _ => False) ∧
                DeflateRestSlack prog.tags s.mem dw1 ∧
                (∀ b, b ≠ sb1 → s.mem.blocks b = m1.blocks b)
            refine vcStmtListGen_append (ss1 := [_]) (ss2 := _) (J := J_out)
              (fun _ => rfl) (fun _ => rfl) ?_ ?_
            · -- Sub-step 1: `if (stream.avail_out == 0) { stream.avail_out = ...; left -= stream.avail_out; }`
              rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
              vc_unfold_to_loop
              vc_member_read
              vc_unfold_to_loop
              vc_split
              · intro hav0
                have hav_nat0 : avOut.toNat = 0 := by revert hav0; simp; omega
                -- `left > (z_size_t)max ? max : (uInt)left`
                have hchunk : ∀ {onB onC : SymState → Prop} {onG : String → SymState → Prop}
                    {rhsTy : CTy} (ch : BitVec IntKind.u32.bits), ch.toNat ≤ leftCur.toNat →
                    vcAssignPlaceFinish prog Zlib.Spec.zlibPointerConfig .eq
                      { regs := compress2ZRegs leftCur errCur lvl1 srcLenCur source1 (.ptr dlb1 dloff1) dest1
                        stack := [("stream", sb1, zStreamCTy)], mem := m1, os := s_loop0.os }
                      [] [] sb1 (Int64.ofInt ((0 : Int64).toInt + 32)) uIntCTy (.int .u32 ch) rhsTy
                      (fun _ _ s2 _ _ =>
                        vcStmtListGen true prog Zlib.Spec.zlibPointerConfig specs.toContracts
                          (prog.fnStatics "compress2_z" ++ prog.globalEnv) (.int .i32)
                          { normal := fun s' => J_out (s'.exitBlock 8 1)
                            onBreak := onB, onContinue := onC
                            onReturn := fun rv m' os' => Compress2ZPost prog gEnv m0 os0 m os
                              [dest, .ptr dlb dloff, source, .int .u64 srcLenU64, .int .i32 lvlI32] rv m' os'
                            onGoto := onG }
                          s2 [.expr (.assign .subEq (.var "left") (.member (.var "stream") "avail_out"))]) := by
                  intro onB onC onG rhsTy ch hch_le
                  vc_member_write
                  vc_unfold_to_loop
                  refine ⟨⟨ch, rfl⟩, fun m2 hwr2 hs2 hmut2 => ?_⟩
                  vc_unfold_to_loop
                  vc_member_read
                  vc_unfold_to_loop; vc_unfold_to_loop
                  refine ⟨⟨_, rfl⟩, fun _ hbv' => ?_⟩
                  subst hbv'
                  simp only [SymState.exitBlock, List.drop, Nat.sub_self, List.length]
                  have ⟨hdw2, hacc2, hgf2, hgi2⟩ := zStream_mut_preserves_deflate hmut2 hsb_not_dw1
                    (Or.inr ⟨by decide, by decide⟩) htc_sb1 hokZ hdw1 hacc1
                  have hsb_some1 : (m1.blocks sb1).isSome = true := by
                    rcases hs1.blk_some with ⟨_, hb⟩; simp [hb]
                  have heff2 : LocalEffect s_loop0.mem m2 s_loop0.os s_loop0.os []
                      (fun b => b = sb1 ∨ b ∈ dw1.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest1 = some b))
                      (fun _ => False) (fun _ => False) :=
                    localEffect_trans_mb heff1
                      (localEffect_of_memMutRange_mb
                        (mb := fun b => b = sb1 ∨ b ∈ dw1.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest1 = some b))
                        hmut2 hsb_some1 (Or.inl rfl))
                      (fun _ _ h => by rcases h with h | h <;> exact h)
                      (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h) (fun _ => by simp)
                  have hsub_nat := u64_sub_u32_toNat leftCur ch hch_le
                  have hs2_clean : StructAt prog.tags m2 sb1 0 zStreamSchema true
                      (FieldVals.ofList [("next_in", nextIn), ("avail_in", .int .u32 avIn),
                        ("next_out", nextOut), ("avail_out", .int .u32 ch)]) := by
                    refine hs2.congr_vals (fun f v hmem hv => ?_)
                    simp only [zStreamSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      simp only [FieldVals.set, FieldVals.ofList, list_lookup_cons, list_lookup_nil,
                        string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
                        Bool.false_eq_true, ↓reduceIte] at hv ⊢
                    all_goals (try cases hv; try rfl)
                  refine ⟨rfl, rfl, leftCur - BitVec.ofInt IntKind.u64.bits (ch.toNat : Int), ch, rfl,
                    libGlobalsOk_of_memMutRange hlib1 hmut2 hsb_m0_1 hsb_err1,
                    structAt_to_typedCell_zStream hs2_clean, hdw2, hacc2,
                    (hgf2 "gzhead").trans hgz1, (hgi2 "wrap").trans hwrap1, hs2_clean,
                    by omega, by omega, heff2, DeflateRestSlack.of_fields (fun fld _ => hgf2 fld) hslk1,
                    fun b hne => hmut2.2.1 b hne⟩
                rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
                vc_member_write
                vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
                have hmax64 : (BitVec.ofInt IntKind.u64.bits ↑(BitVec.ofInt IntKind.u32.bits (-1)).toNat).toNat = 4294967295 := by decide
                vc_split
                · intro hgt
                  rw [hmax64] at hgt; simp at hgt
                  vc_unfold_to_loop; vc_unfold_to_loop
                  exact hchunk (BitVec.ofInt IntKind.u32.bits (-1)) (by
                    have hmax : (BitVec.ofInt IntKind.u32.bits (-1)).toNat = 4294967295 := by decide
                    omega)
                · intro hle
                  rw [hmax64] at hle; simp at hle
                  have hle_u32 : leftCur.toNat ≤ 4294967295 :=
                    Classical.byContradiction fun hgt => absurd (hle (by omega)) (by decide)
                  vc_unfold_to_loop; vc_unfold_to_loop
                  exact hchunk (BitVec.ofInt IntKind.u32.bits (leftCur.toNat : Int)) (by
                    rw [u32_ofInt_u64_toNat leftCur hle_u32]; exact Nat.le_refl _)
              · intro _
                exact ⟨rfl, rfl, leftCur, avOut, rfl, hlib1, htc_sb1, hdw1, hacc1, hgz1, hwrap1,
                  hs1, rfl, hw_sum, heff1, hslk1, fun _ _ => rfl⟩
            · -- Sub-step 2 + 3: `if (stream.avail_in == 0) { ... }; err = deflate(&stream, ...);`
              intro s_o ⟨hos_o, hstk_o, left1, avOut1, hregs_o, hlib_o, htc_sb_o, hdw_o, hacc_o,
                hgz_o, hwrap_o, hs_o, hsum_o, hw_sum_o, heff_o, hslk_o, hmo_other⟩
              cases s_o with | mk r_o st_o m_o os_o =>
              dsimp only at hos_o hstk_o hregs_o hlib_o htc_sb_o hdw_o hacc_o hgz_o hwrap_o hs_o heff_o hmo_other
              subst os_o; subst st_o; subst r_o
              let J_in : SymState → Prop := fun s =>
                s.os = s_loop0.os ∧ s.stack = [("stream", sb1, zStreamCTy)] ∧
                ∃ (srcLen1 : BitVec IntKind.u64.bits) (avIn1 : BitVec IntKind.u32.bits),
                  s.regs = compress2ZRegs left1 errCur lvl1 srcLen1 source1 (.ptr dlb1 dloff1) dest1 ∧
                  LibGlobalsOk prog gEnv m0 os0 s.mem s.os ∧
                  TypedCell prog.tags s.mem (.ptr sb1 0) (.structTy "z_stream_s") ∧
                  DeflateStateInv prog.tags gEnv s.mem (.ptr sb1 0) dw1 ∧
                  StreamAccumulatorsInit prog.tags s.mem (.ptr sb1 0) ∧
                  readField? prog.tags s.mem (.ptr dw1.stBid 0) "internal_state" "gzhead" = some .null ∧
                  readIntField? prog.tags s.mem (.ptr dw1.stBid 0) "internal_state" "wrap" = some wrapCur ∧
                  StructAt prog.tags s.mem sb1 0 zStreamSchema true
                    (FieldVals.ofList [("next_in", nextIn), ("avail_in", .int .u32 avIn1),
                      ("next_out", nextOut), ("avail_out", .int .u32 avOut1)]) ∧
                  srcLen1.toNat + avIn1.toNat = srcLenCur.toNat + avIn.toNat ∧
                  consumed + avIn1.toNat + srcLen1.toNat = srcLen0.toNat ∧
                  (srcLen1.toNat ≠ 0 → avIn1.toNat ≠ 0) ∧
                  LocalEffect s_loop0.mem s.mem s_loop0.os s.os []
                    (fun b => b = sb1 ∨ b ∈ dw1.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest1 = some b))
                    (fun _ => False) (fun _ => False) ∧
                  DeflateRestSlack prog.tags s.mem dw1 ∧
                  (∀ b, b ≠ sb1 → s.mem.blocks b = m1.blocks b)
              refine vcStmtListGen_append (ss1 := [_]) (ss2 := [_]) (J := J_in)
                (fun _ => rfl) (fun _ => rfl) ?_ ?_
              · -- Sub-step 2: `if (stream.avail_in == 0) { stream.avail_in = ...; sourceLen -= stream.avail_in; }`
                rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
                vc_unfold_to_loop
                vc_member_read
                vc_unfold_to_loop
                vc_split
                · intro havi0
                  have havi_nat0 : avIn.toNat = 0 := by revert havi0; simp; omega
                  have hchunk_in : ∀ {onB onC : SymState → Prop} {onG : String → SymState → Prop}
                      {rhsTy : CTy} (ch : BitVec IntKind.u32.bits), ch.toNat ≤ srcLenCur.toNat →
                      (srcLenCur.toNat - ch.toNat ≠ 0 → ch.toNat ≠ 0) →
                      vcAssignPlaceFinish prog Zlib.Spec.zlibPointerConfig .eq
                        { regs := compress2ZRegs left1 errCur lvl1 srcLenCur source1 (.ptr dlb1 dloff1) dest1
                          stack := [("stream", sb1, zStreamCTy)], mem := m_o, os := s_loop0.os }
                        [] [] sb1 (Int64.ofInt ((0 : Int64).toInt + 8)) uIntCTy (.int .u32 ch) rhsTy
                        (fun _ _ s2 _ _ =>
                          vcStmtListGen true prog Zlib.Spec.zlibPointerConfig specs.toContracts
                            (prog.fnStatics "compress2_z" ++ prog.globalEnv) (.int .i32)
                            { normal := fun s' => J_in (s'.exitBlock 8 1)
                              onBreak := onB, onContinue := onC
                              onReturn := fun rv m' os' => Compress2ZPost prog gEnv m0 os0 m os
                                [dest, .ptr dlb dloff, source, .int .u64 srcLenU64, .int .i32 lvlI32] rv m' os'
                              onGoto := onG }
                            s2 [.expr (.assign .subEq (.var "sourceLen") (.member (.var "stream") "avail_in"))]) := by
                    intro onB onC onG rhsTy ch hch_le hnz
                    vc_member_write
                    vc_unfold_to_loop
                    refine ⟨⟨ch, rfl⟩, fun m2 hwr2 hs2 hmut2 => ?_⟩
                    vc_unfold_to_loop
                    vc_member_read
                    vc_unfold_to_loop; vc_unfold_to_loop
                    refine ⟨⟨_, rfl⟩, fun _ hbv' => ?_⟩
                    subst hbv'
                    simp only [SymState.exitBlock, List.drop, Nat.sub_self, List.length]
                    have ⟨hdw2, hacc2, hgf2, hgi2⟩ := zStream_mut_preserves_deflate hmut2 hsb_not_dw1
                      (Or.inl (by decide)) htc_sb_o hokZ hdw_o hacc_o
                    have hsb_some_o : (m_o.blocks sb1).isSome = true := by
                      rcases hs_o.blk_some with ⟨_, hb⟩; simp [hb]
                    have heff2 : LocalEffect s_loop0.mem m2 s_loop0.os s_loop0.os []
                        (fun b => b = sb1 ∨ b ∈ dw1.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest1 = some b))
                        (fun _ => False) (fun _ => False) :=
                      localEffect_trans_mb heff_o
                        (localEffect_of_memMutRange_mb
                          (mb := fun b => b = sb1 ∨ b ∈ dw1.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest1 = some b))
                          hmut2 hsb_some_o (Or.inl rfl))
                        (fun _ _ h => by rcases h with h | h <;> exact h)
                        (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h) (fun _ => by simp)
                    have hsub_nat := u64_sub_u32_toNat srcLenCur ch hch_le
                    have hs2_clean : StructAt prog.tags m2 sb1 0 zStreamSchema true
                        (FieldVals.ofList [("next_in", nextIn), ("avail_in", .int .u32 ch),
                          ("next_out", nextOut), ("avail_out", .int .u32 avOut1)]) := by
                      refine hs2.congr_vals (fun f v hmem hv => ?_)
                      simp only [zStreamSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
                      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        simp only [FieldVals.set, FieldVals.ofList, list_lookup_cons, list_lookup_nil,
                          string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
                          Bool.false_eq_true, ↓reduceIte] at hv ⊢
                      all_goals (try cases hv; try rfl)
                    refine ⟨rfl, rfl, srcLenCur - BitVec.ofInt IntKind.u64.bits (ch.toNat : Int), ch, rfl,
                      libGlobalsOk_of_memMutRange hlib_o hmut2 hsb_m0_1 hsb_err1,
                      structAt_to_typedCell_zStream hs2_clean, hdw2, hacc2,
                      (hgf2 "gzhead").trans hgz_o, (hgi2 "wrap").trans hwrap_o, hs2_clean,
                      by omega, by omega, fun hne => hnz (by rw [hsub_nat] at hne; exact hne),
                      heff2, DeflateRestSlack.of_fields (fun fld _ => hgf2 fld) hslk_o,
                      fun b hne => (hmut2.2.1 b hne).trans (hmo_other b hne)⟩
                  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
                  vc_member_write
                  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
                  have hmax64 : (BitVec.ofInt IntKind.u64.bits ↑(BitVec.ofInt IntKind.u32.bits (-1)).toNat).toNat = 4294967295 := by decide
                  vc_split
                  · intro hgt
                    rw [hmax64] at hgt; simp at hgt
                    vc_unfold_to_loop; vc_unfold_to_loop
                    exact hchunk_in (BitVec.ofInt IntKind.u32.bits (-1)) (by
                      have hmax : (BitVec.ofInt IntKind.u32.bits (-1)).toNat = 4294967295 := by decide
                      omega) (fun _ => by decide)
                  · intro hle
                    rw [hmax64] at hle; simp at hle
                    have hle_u32 : srcLenCur.toNat ≤ 4294967295 :=
                      Classical.byContradiction fun hgt => absurd (hle (by omega)) (by decide)
                    vc_unfold_to_loop; vc_unfold_to_loop
                    exact hchunk_in (BitVec.ofInt IntKind.u32.bits (srcLenCur.toNat : Int)) (by
                      rw [u32_ofInt_u64_toNat srcLenCur hle_u32]; exact Nat.le_refl _)
                      (fun hne => absurd (by rw [u32_ofInt_u64_toNat srcLenCur hle_u32]; omega) hne)
                · intro havi_ne
                  exact ⟨rfl, rfl, srcLenCur, avIn, rfl, hlib_o, htc_sb_o, hdw_o, hacc_o,
                    hgz_o, hwrap_o, hs_o, rfl, hc_sum,
                    fun _ => by revert havi_ne; simp; intro h h0; exact absurd (h h0) (by decide), heff_o, hslk_o, hmo_other⟩
              · -- Sub-step 3: `err = deflate(&stream, sourceLen ? Z_NO_FLUSH : Z_FINISH);` + `while (err == Z_OK)`
                intro s_i ⟨hos_i, hstk_i, srcLen1, avIn1, hregs_i, hlib_i, htc_sb_i, hdw_i, hacc_i,
                  hgz_i, hwrap_i, hs_i, hsum_i, hc_sum_i, hnz_i, heff_i, hslk_i, hmi_other⟩
                cases s_i with | mk r_i st_i m_i os_i =>
                dsimp only at hos_i hstk_i hregs_i hlib_i htc_sb_i hdw_i hacc_i hgz_i hwrap_i hs_i heff_i hmi_other
                subst os_i; subst st_i; subst r_i
                -- Shared continuation after evaluating `flush = sourceLen ? 0 : 4`
                have hcall_deflate : ∀ (flushBv : BitVec IntKind.i32.bits)
                    (K_nv : Val → Mem → OSState → Prop),
                    0 ≤ flushBv.toInt → flushBv.toInt ≤ 4 →
                    (0 < avIn1.toNat ∨ flushBv.toInt = 4) →
                    (∀ (r_def : BitVec IntKind.i32.bits) (m_def : Mem),
                      let s3 : SymState :=
                        { regs := compress2ZRegs left1 r_def lvl1 srcLen1 source1 (.ptr dlb1 dloff1) dest1
                          stack := [("stream", sb1, zStreamCTy)], mem := m_def, os := s_loop0.os }
                      (r_def.toInt = 0 → compress2ZMeas prog.tags s3 < n) →
                      compress2ZLoopInv prog gEnv m0 os0 s_loop0 (compress2ZMeas prog.tags s3) s3 →
                      K_nv (.int .i32 r_def) m_def s_loop0.os) →
                    (match Sem.coerceCallArgs m_i hd.deflate.spec.paramTys hd.deflate.spec.variadic
                        [(.ptr sb1 0, .ptr zStreamCTy), (.int .i32 flushBv, .int .i32)] with
                     | some coerced =>
                       hd.deflate.spec.pre m_i s_loop0.os coerced ∧
                       ∀ rv m' os', hd.deflate.spec.post m_i s_loop0.os coerced rv m' os' →
                         vcCast m' (.int .i32) rv fun cv _ =>
                           ValScalarTyped (.int .i32) cv ∧
                           vcBindVal cv fun nv => K_nv nv m' os'
                     | none => False) := by
                  intro flushBv K_nv hfl0 hfl4 hguard hK
                  have hco_def : Sem.coerceCallArgs m_i hd.deflate.spec.paramTys hd.deflate.spec.variadic
                      [(.ptr sb1 0, .ptr zStreamCTy), (.int .i32 flushBv, .int .i32)] =
                      some [.ptr sb1 0, .int .i32 flushBv] := by
                    rw [hd.deflate.paramTys_eq, hd.deflate.variadic_eq]
                    unfold Sem.coerceCallArgs
                    simp [Zlib.Deflate.deflateTU_fn_deflate, Sem.castVal, CTy.unqual, CTy.isVoid,
                      CTy.intKind?, Sem.ofIntCast, IntKind.signed, BitVec.ofInt_toInt]
                  have hco_def_match : ∀ (P : List Val → Prop), P [.ptr sb1 0, .int .i32 flushBv] →
                      (match Sem.coerceCallArgs m_i hd.deflate.spec.paramTys hd.deflate.spec.variadic
                          [(.ptr sb1 0, .ptr zStreamCTy), (.int .i32 flushBv, .int .i32)] with
                       | some coerced => P coerced | none => False) :=
                    fun P hP => by rw [hco_def]; exact hP
                  apply hco_def_match
                  -- Discharge `DeflatePre`
                  have hdef_pre : hd.deflate.spec.pre m_i s_loop0.os [.ptr sb1 0, .int .i32 flushBv] := by
                    rw [hd.deflate.pre_eq]
                    refine ⟨hlib_i, .ptr sb1 0, flushBv, rfl, Or.inr ⟨sb1, 0, dw1, nextIn, nextOut,
                      avIn1.toNat, avOut1.toNat, (fun b => b ∈ dw1.ownedList), .null,
                      rfl, htc_sb_i, hdw_i, hacc_i.1, hacc_i.2.1, hacc_i.2.2.2, fun _ hb => hb,
                      hgz_i, Or.inr ⟨Or.inl rfl, Or.inl rfl⟩, hsb_not_dw1, hdw_fresh1, hsb_m0_1, hsb_err1,
                      structAt_readField?_zStream hs_i (fld := "next_in")
                        (fd := ⟨"next_in", 0, .ptr (.const_ bytefCTy), 8, 8⟩) rfl rfl,
                      structAt_readNatField?_u32 hs_i (fld := "avail_in")
                        (fd := ⟨"avail_in", 8, uIntCTy, 4, 4⟩) rfl rfl,
                      structAt_readField?_zStream hs_i (fld := "next_out")
                        (fd := ⟨"next_out", 24, .ptr bytefCTy, 8, 8⟩) rfl rfl,
                      structAt_readNatField?_u32 hs_i (fld := "avail_out")
                        (fd := ⟨"avail_out", 32, uIntCTy, 4, 4⟩) rfl rfl,
                      ?_, ?_, ?_, hslk_i⟩⟩
                    · -- `avail_in` readability + disjointness
                      by_cases havi : avIn1.toNat = 0
                      · exact Or.inl havi
                      · right
                        rcases hsrc1 with hs0 | ⟨srcb, srcoff, rfl, hsrc_ne_sb, hsrc_not_dw, _, hrd1, rfl⟩
                        · omega
                        · have hrd_i : Readable m_i (.ptr srcb srcoff) srcLen0.toNat :=
                            readable_congr_block (hmi_other srcb hsrc_ne_sb) hrd1
                          refine ⟨readable_slice_u8 hrd_i (by omega), fun b hb hbad => ?_⟩
                          simp only [PtrBlock, Option.some.injEq] at hb; subst hb
                          rcases hbad with h | h
                          · exact hsrc_not_dw h
                          · exact hsrc_ne_sb h
                    · -- `avail_out` writability + disjointness
                      by_cases havo : avOut1.toNat = 0
                      · exact Or.inl havo
                      · right
                        rcases hdest1 with ⟨_, hl0, _⟩ | ⟨db, doff, rfl, hdb_ne_sb, hdb_not_dw, hcase⟩
                        · omega
                        · rcases hcase with ⟨hl0, _, _⟩ | ⟨hlpos, hwr0, rfl⟩
                          · omega
                          · rcases hwr0 with ⟨_, _, dblk, hptr, hdb_m0, hp0, hin0⟩
                            cases hptr
                            obtain ⟨dblk', hdb_i, hmeta, _⟩ := heff_i.2.2.2.1 db dblk hdb_m0
                              (Or.inr (Or.inr (Or.inr ⟨hlpos, rfl⟩))) id
                            have hwr_i : Writable m_i (.ptr db doff) left0.toNat :=
                              writable_of_blockMetaEq ⟨db, doff, dblk, rfl, hdb_m0, hp0, hin0⟩ hdb_m0 hdb_i hmeta
                            refine ⟨writable_slice_u8 hwr_i (by omega), fun b hb hbad => ?_⟩
                            simp only [PtrBlock, Option.some.injEq] at hb; subst hb
                            rcases hbad with h | h
                            · exact hdb_not_dw h
                            · exact hdb_ne_sb h
                    · -- `next_in` and `next_out` slices are separated
                      by_cases havi : avIn1.toNat = 0
                      · cases nextIn <;> cases nextOut <;> simp [SeparatedSlices, havi]
                      · by_cases havo : avOut1.toNat = 0
                        · cases nextIn <;> cases nextOut <;> simp [SeparatedSlices, havo]
                        · rcases hsrc1 with hs0 | ⟨srcb, srcoff, rfl, _, _, hsep_ds, hrd1, rfl⟩
                          · omega
                          · rcases hdest1 with ⟨_, hl0, _⟩ | ⟨db, doff, rfl, _, _, hcase⟩
                            · omega
                            · rcases hcase with ⟨hl0, _, _⟩ | ⟨_, hwr0, rfl⟩
                              · omega
                              · obtain ⟨_, _, sblk, hps, _, hins, _⟩ := hrd1; cases hps
                                obtain ⟨_, _, dblk, hpd, _, _, hind⟩ := hwr0; cases hpd
                                obtain ⟨hs0', hssz⟩ := inBounds_iff.mp hins
                                obtain ⟨hd0', hdsz⟩ := inBounds_iff.mp hind
                                have hlimS := sblk.sizeLt; rw [ptrDiffLimit_val] at hlimS
                                have hlimD := dblk.sizeLt; rw [ptrDiffLimit_val] at hlimD
                                have htiS : (Int64.ofInt (srcoff.toInt + (consumed : Nat))).toInt =
                                    srcoff.toInt + (consumed : Nat) := int64_ofInt_toInt (by omega) (by omega)
                                have htiD : (Int64.ofInt (doff.toInt + (written : Nat))).toInt =
                                    doff.toInt + (written : Nat) := int64_ofInt_toInt (by omega) (by omega)
                                exact separatedSlices_subranges' (separatedSlices_symm' hsep_ds)
                                  (by rw [htiS]; omega) (by rw [htiS]; omega)
                                  (by rw [htiD]; omega) (by rw [htiD]; omega)
                  refine ⟨hdef_pre, fun rv_def m_def os_def hdef_post => ?_⟩
                  rw [hd.deflate.post_eq] at hdef_post
                  rcases hdef_post with ⟨⟨⟨⟨hos_def, hlib_def, strm_p, fl_p, r_def, hargs_def, hret_def, hdef_cases⟩,
                    strm_p2, mr_def, mb_def, hhead_def, heff_def_raw, _, hmut_def⟩, _⟩, _⟩
                  subst os_def; subst rv_def
                  injection hargs_def with hsp hflp; subst hsp
                  injection hflp with hfl_eq _; cases hfl_eq
                  simp only [List.head?_cons, Option.some.injEq] at hhead_def; subst hhead_def
                  rcases hdef_cases with ⟨hnull, _⟩ |
                    ⟨sb2, soff2, dw2, ni_pre, ni_post, no_pre, no_post, ai_pre, ai_post, ao_pre, ao_post,
                     wrap0, hd0, hptr_eq, hdw2_pre, hdw2_post, hacc_imp, hwrap0_r, hhd0_r, hhd_post, hwrap_imp,
                     hni_pre, hai_pre, hno_pre, hao_pre, hni_post, hai_post, hno_post, hao_post,
                     hai_le, hao_le, hai_eq, hai_lt, hao_eq, hao_lt, _, hprog, _, _, _, _, _, _, _, hslk_def⟩
                  · cases hnull
                  · injection hptr_eq with hsb2 hsoff2; subst hsb2; subst hsoff2
                    -- Identify `dw2 = dw1`, `wrap0 = wrapCur`, `hd0 = .null`, `ni_pre = nextIn`, `ai_pre = avIn1.toNat`, `no_pre = nextOut`, `ao_pre = avOut1.toNat`
                    have hdw2_eq : dw2 = dw1 := deflateStateInv_unique hdw2_pre hdw_i
                    subst dw2
                    rw [hwrap_i] at hwrap0_r; injection hwrap0_r with hwrap0_eq; subst wrap0
                    rw [hgz_i] at hhd0_r; injection hhd0_r with hhd0_eq; subst hd0
                    obtain ⟨wrap', hwrap'_r, hwrap'_ne⟩ := hwrap_imp hwrap_ne
                    have hni_eq : ni_pre = nextIn := by
                      have h := structAt_readField?_zStream hs_i (fld := "next_in")
                        (fd := ⟨"next_in", 0, .ptr (.const_ bytefCTy), 8, 8⟩) rfl rfl
                      rw [h] at hni_pre; exact (Option.some.inj hni_pre).symm
                    subst ni_pre
                    have hno_eq : no_pre = nextOut := by
                      have h := structAt_readField?_zStream hs_i (fld := "next_out")
                        (fd := ⟨"next_out", 24, .ptr bytefCTy, 8, 8⟩) rfl rfl
                      rw [h] at hno_pre; exact (Option.some.inj hno_pre).symm
                    subst no_pre
                    have hai_eq_pre : ai_pre = avIn1.toNat := by
                      have h := structAt_readNatField?_u32 hs_i (fld := "avail_in")
                        (fd := ⟨"avail_in", 8, uIntCTy, 4, 4⟩) rfl rfl
                      rw [h] at hai_pre; exact (Option.some.inj hai_pre).symm
                    subst ai_pre
                    have hao_eq_pre : ao_pre = avOut1.toNat := by
                      have h := structAt_readNatField?_u32 hs_i (fld := "avail_out")
                        (fd := ⟨"avail_out", 32, uIntCTy, 4, 4⟩) rfl rfl
                      rw [h] at hao_pre; exact (Option.some.inj hao_pre).symm
                    subst ao_pre
                    -- Extract post-call `avIn2`, `avOut2 : BitVec 32`
                    obtain ⟨avIn2, hrv_ai2, havIn2_eq⟩ := readNatField?_zStream_u32 hokZ
                      (fld := "avail_in") (fd := ⟨"avail_in", 8, uIntCTy, 4, 4⟩) rfl rfl hai_post
                    obtain ⟨avOut2, hrv_ao2, havOut2_eq⟩ := readNatField?_zStream_u32 hokZ
                      (fld := "avail_out") (fd := ⟨"avail_out", 32, uIntCTy, 4, 4⟩) rfl rfl hao_post
                    -- Compose `LocalEffect s_loop0.mem m_def`
                    have heff_def_mb : LocalEffect m_i m_def s_loop0.os s_loop0.os []
                        (fun b => b = sb1 ∨ b ∈ dw1.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest1 = some b))
                        (fun _ => False) (fun _ => False) :=
                      localEffect_to_mb_only heff_def_raw
                        (fun b hb => by
                          have h1 := hmut_def sb1 0 dw1 nextOut avOut1.toNat ao_post rfl hdw_i
                            hno_pre hao_pre hao_post b hb
                          rcases h1 with h | h | ⟨hlt, hpd⟩
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · right; right
                            rcases hdest1 with ⟨_, hl0, _⟩ | ⟨db, doff, rfl, _, _, hcase⟩
                            · omega
                            · rcases hcase with ⟨hl0, _, _⟩ | ⟨hlpos, _, rfl⟩
                              · omega
                              · exact ⟨hlpos, by simpa [PtrBlock] using hpd⟩)
                        (fun _ hf => hf)
                    have heff_post : LocalEffect s_loop0.mem m_def s_loop0.os s_loop0.os []
                        (fun b => b = sb1 ∨ b ∈ dw1.ownedList ∨ (left0.toNat > 0 ∧ PtrBlock dest1 = some b))
                        (fun _ => False) (fun _ => False) :=
                      localEffect_trans_mb heff_i heff_def_mb
                        (fun _ _ h => by rcases h with h | h <;> exact h)
                        (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h) (fun _ => by simp)
                    have htc_sb_def : TypedCell prog.tags m_def (.ptr sb1 0) (.structTy "z_stream_s") := by
                      rcases htc_sb_i with ⟨_, _, sblk, hptr, hsblk, hp, hin, hal⟩
                      cases hptr
                      obtain ⟨sblk', hsblk', hmeta, _⟩ := heff_def_mb.2.2.2.1 sb1 sblk hsblk (Or.inr (Or.inl rfl)) id
                      exact ⟨sb1, 0, sblk', rfl, hsblk', hmeta.2.2.1.symm ▸ hp,
                        by simpa [Mem.inBounds, hmeta.1] using hin,
                        by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal⟩
                    have hs_def := structAt_zStream_of_fields hokZ htc_sb_def hni_post hrv_ai2 hno_post hrv_ao2
                    -- Build post-iteration `compress2ZLoopInv`
                    let s3 : SymState :=
                      { regs := compress2ZRegs left1 r_def lvl1 srcLen1 source1 (.ptr dlb1 dloff1) dest1
                        stack := [("stream", sb1, zStreamCTy)]
                        mem := m_def
                        os := s_loop0.os }
                    have hmeas3 : compress2ZMeas prog.tags s3 =
                        left1.toNat + avOut2.toNat + srcLen1.toNat + avIn2.toNat := by
                      unfold compress2ZMeas regU64Nat stkStreamU32Nat
                      simp only [s3, compress2ZRegs, RegEnv.lookup_cons, list_lookup_cons,
                        string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
                        Bool.false_eq_true, ↓reduceIte]
                      rw [hao_post, hai_post, havOut2_eq, havIn2_eq]
                      rfl
                    have hinv3 : compress2ZLoopInv prog gEnv m0 os0 s_loop0 (compress2ZMeas prog.tags s3) s3 := by
                      refine ⟨rfl, hstk0_eq.symm, sb1, dw1, dest1, dlb1, dloff1, left0, source1, srcLen0, lvl1,
                        left1, srcLen1, r_def, written + (avOut1.toNat - avOut2.toNat), avOut2,
                        consumed + (avIn1.toNat - avIn2.toNat), avIn2, ni_post, no_post, wrap',
                        hstk0_eq, hregs0_eq, rfl, hlib_def, htc_sb_def, hdw2_post, hdw0, hacc_imp hacc_i,
                        hhd_post, hwrap'_r, hwrap'_ne, hsb_not_dw1, hdw_fresh1, hsb_m0_1, hsb_err1,
                        hdl_ne_sb1, hdl_not_dw1, htc_dl0, hdl_m0_1, hdl_err1, hs_def, hmeas3,
                        by omega, ?_, by omega, ?_, heff_post, hslk_def⟩
                      · -- Output pointer relation
                        rcases hdest1 with ⟨rfl, hl0, rfl⟩ | ⟨db, doff, rfl, hdb_ne_sb, hdb_not_dw, hcase⟩
                        · have hao_e : ao_post = avOut1.toNat := by omega
                          exact Or.inl ⟨rfl, hl0, hao_eq hao_e⟩
                        · rcases hcase with ⟨hl0, hrd0, rfl⟩ | ⟨hlpos, hwr0, rfl⟩
                          · have hao_e : ao_post = avOut1.toNat := by omega
                            exact Or.inr ⟨db, doff, rfl, hdb_ne_sb, hdb_not_dw,
                              Or.inl ⟨hl0, hrd0, hao_eq hao_e⟩⟩
                          · refine Or.inr ⟨db, doff, rfl, hdb_ne_sb, hdb_not_dw, Or.inr ⟨hlpos, hwr0, ?_⟩⟩
                            by_cases hao_e : ao_post = avOut1.toNat
                            · rw [hao_eq hao_e]; have : avOut1.toNat - avOut2.toNat = 0 := by omega
                              rw [this, Nat.add_zero]
                            · obtain ⟨ob, ooff, hno_ptr, hno'_eq, _⟩ := hao_lt (by omega)
                              injection hno_ptr with hob hooff; subst hob; subst hooff
                              rw [hno'_eq]
                              rcases hwr0 with ⟨_, _, dblk, hptr, _, _, hin0⟩
                              cases hptr
                              have hin0' := inBounds_iff.mp hin0
                              have hszlt := dblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
                              rw [← havOut2_eq]
                              rw [show (avOut1.toNat : Int) - (avOut2.toNat : Int) =
                                  ((avOut1.toNat - avOut2.toNat : Nat) : Int) by omega]
                              exact congrArg (Val.ptr db) (zStream_nextOut_add_assoc doff written
                                (avOut1.toNat - avOut2.toNat) hin0'.1 (by omega))
                      · -- Input pointer relation
                        rcases hsrc1 with hs0 | ⟨srcb, srcoff, rfl, hsrc_ne_sb, hsrc_not_dw, hsep_ds, hrd1, rfl⟩
                        · exact Or.inl hs0
                        · have hrd_i : Readable m_i (.ptr srcb srcoff) srcLen0.toNat :=
                            readable_congr_block (hmi_other srcb hsrc_ne_sb) hrd1
                          have hrd_def : Readable m_def (.ptr srcb srcoff) srcLen0.toNat := by
                            have ⟨_, _, sblk_i, hps_i, hsb_i, _, _⟩ := hrd_i
                            cases hps_i
                            have hsrc_unch : ∀ (hno_hit : ¬ (ao_post < avOut1.toNat ∧ PtrBlock nextOut = some srcb)),
                                m_def.blocks srcb = m_i.blocks srcb := fun hno_hit =>
                              heff_def_raw.2.2.1 srcb (by simp [hsb_i])
                                (fun ht => by
                                  rcases hmut_def sb1 0 dw1 nextOut avOut1.toNat ao_post rfl hdw_i
                                      hno_pre hao_pre hao_post srcb (Or.inl ht) with h | h | h
                                  · exact hsrc_ne_sb h
                                  · exact hsrc_not_dw h
                                  · exact hno_hit h)
                                (fun hm => by
                                  rcases hmut_def sb1 0 dw1 nextOut avOut1.toNat ao_post rfl hdw_i
                                      hno_pre hao_pre hao_post srcb (Or.inr hm) with h | h | h
                                  · exact hsrc_ne_sb h
                                  · exact hsrc_not_dw h
                                  · exact hno_hit h) id
                            by_cases hao_e : ao_post = avOut1.toNat
                            · exact readable_congr_block (hsrc_unch (by omega)) hrd_i
                            · obtain ⟨ob, ooff, hno_ptr, _, _, hpor_def, _⟩ := hao_lt (by omega)
                              rcases hdest1 with ⟨_, hl0, _⟩ | ⟨db, doff, rfl, _, _, hcase⟩
                              · omega
                              · rcases hcase with ⟨hl0, _, _⟩ | ⟨_, hwr0, hno_eq'⟩
                                · omega
                                · rw [hno_eq'] at hno_ptr
                                  injection hno_ptr with hob hooff; subst hob; subst hooff
                                  obtain ⟨_, _, dblk, hpd, _, _, hind⟩ := hwr0; cases hpd
                                  obtain ⟨hd0', hdsz⟩ := inBounds_iff.mp hind
                                  have hlimD := dblk.sizeLt; rw [ptrDiffLimit_val] at hlimD
                                  have htiD : (Int64.ofInt (doff.toInt + (written : Nat))).toInt =
                                      doff.toInt + (written : Nat) := int64_ofInt_toInt (by omega) (by omega)
                                  have hsep_sub : SeparatedSlices (.ptr srcb srcoff) srcLen0.toNat
                                      (.ptr db (Int64.ofInt (doff.toInt + (written : Nat)))) avOut1.toNat :=
                                    separatedSlices_subranges' (separatedSlices_symm' hsep_ds)
                                      (Int.le_refl _) (Int.le_refl _) (by rw [htiD]; omega) (by rw [htiD]; omega)
                                  exact readable_of_preservesOutsideRange hrd_i hpor_def
                                    (fun hne => hsrc_unch (by
                                      rintro ⟨_, hp⟩
                                      rw [hno_eq'] at hp; simp only [PtrBlock, Option.some.injEq] at hp
                                      exact hne hp.symm))
                                    hsep_sub
                          refine Or.inr ⟨srcb, srcoff, rfl, hsrc_ne_sb, hsrc_not_dw, hsep_ds, hrd_def, ?_⟩
                          by_cases hai_e : ai_post = avIn1.toNat
                          · rw [hai_eq hai_e]; have : avIn1.toNat - avIn2.toNat = 0 := by omega
                            rw [this, Nat.add_zero]
                          · obtain ⟨ib, ioff, hni_ptr, hni'_eq, _⟩ := hai_lt (by omega)
                            injection hni_ptr with hib hioff; subst hib; subst hioff
                            rw [hni'_eq]
                            rcases hrd1 with ⟨_, _, sblk, hptr, _, hin0, _⟩
                            cases hptr
                            have hin0' := inBounds_iff.mp hin0
                            have hszlt := sblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
                            rw [← havIn2_eq]
                            rw [show (avIn1.toNat : Int) - (avIn2.toNat : Int) =
                                ((avIn1.toNat - avIn2.toNat : Nat) : Int) by omega]
                            exact congrArg (Val.ptr srcb) (zStream_nextOut_add_assoc srcoff consumed
                              (avIn1.toNat - avIn2.toNat) hin0'.1 (by omega))
                    vc_unfold_to_loop
                    refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
                    subst bv'
                    exact hK r_def m_def
                      (fun hr_int0 => by
                        have hdec := hprog hwrap_ne rfl hfl0 hfl4
                          (hguard.elim Or.inl (fun h4 => Or.inr (Or.inl h4))) hr_int0
                        change compress2ZMeas prog.tags s3 < n
                        omega)
                      hinv3
                -- Unfold `err = deflate(&stream, sourceLen ? Z_NO_FLUSH : Z_FINISH);`
                rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
                vc_unfold_to_loop; vc_unfold_to_loop
                have hlu_d : (prog.fnStatics "compress2_z" ++ prog.globalEnv).lookup "deflate" = none :=
                  baseEnv_lookup_none h h.prog_fnStatics_compress2_z (by decide)
                have henum_d : Sem.enumConst? prog.tags "deflate" = none :=
                  enumConst_prog_none h "deflate" (by decide)
                have hproto_d := h.prog_fnProtos_deflate
                have hspec_d := compress2ZSpecs_deflate hd
                dsimp only [vcVarCont, List.lookup]
                rw [hlu_d, henum_d, hproto_d]
                dsimp only [CTy.unqual]
                rw [hspec_d]
                refine ⟨hd.deflate.sym_eq,
                  by rw [hd.deflate.retTy_eq]; rfl,
                  by rw [hd.deflate.paramTys_eq]; rfl,
                  hd.deflate.variadic_eq.symm, ?_⟩
                vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
                vc_split
                · intro hsl0
                  vc_unfold_to_loop
                  refine hcall_deflate 0 _ (by decide) (by decide) (Or.inl (by
                    have := hnz_i (by revert hsl0; simp; intro h h0; exact h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))); omega))
                    (fun r_def m_def hlt hinv3 => ?_)
                  vc_unfold_to_loop; vc_unfold_to_loop
                  vc_split
                  · intro hr0; exact ⟨hlt (by revert hr0; simp; omega), hinv3⟩
                  · intro _; exact hinv3
                · intro _
                  vc_unfold_to_loop
                  refine hcall_deflate 4 _ (by decide) (by decide) (Or.inr (by decide)) (fun r_def m_def hlt hinv3 => ?_)
                  vc_unfold_to_loop; vc_unfold_to_loop
                  vc_split
                  · intro hr0; exact ⟨hlt (by revert hr0; simp; omega), hinv3⟩
                  · intro _; exact hinv3
      · exact False.elim (hne hr0)

/-- Modular terminating `FrozenCallSpec` for `compress2_z`. -/
noncomputable def compress2ZFrozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Compress.compressTU_fn_compress2_z
      (Compress2ZPre prog gEnv m0 os0) (Compress2ZPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local
    (SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (fun _ => none)
      hd.deflateEnd.spec) hd.deflate.spec) hd.deflateInit_.spec)
    Zlib.Compress.compressTU_fn_compress2_z
    (compress2ZAnn prog gEnv m0 os0)
    (Compress2ZPre prog gEnv m0 os0) (Compress2ZPost prog gEnv m0 os0)
    h.prog_fns_compress2_z
    (compress2ZAnn_erase prog gEnv m0 os0)
    (fun p hp => by
      simp only [Zlib.Compress.compressTU_fn_compress2_z, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
    (Or.inl (by decide))
    (fun hle hblks ⟨hos, hlib, dest, destLen, source, sourceLen, level, r, hargs, hret, heff, hrd⟩ =>
      ⟨hos, libGlobalsOk_of_blocks_eq hlib hblks, dest, destLen, source, sourceLen, level, r,
        hargs, hret, heff.post_ext hle hblks,
        fun dlb dloff dlen hdl hrm => by
          obtain ⟨dlen', hrd'⟩ := hrd dlb dloff dlen hdl hrm
          exact ⟨dlen', by rw [hdl, readU64?_congr_block (hblks dlb), ← hdl]; exact hrd'⟩⟩)
    (fun hslot ⟨hlib, dest, destLen, source, sourceLen, level, hargs, hdt, hst, hsrc, hdl⟩ => by
      refine ⟨hslot.libGlobalsOk hlib, dest, destLen, source, sourceLen, level, hargs, hdt, hst, ?_, ?_⟩
      · rcases hsrc with h0 | hnull | ⟨hr, hsep_sd⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hnull)
        · exact Or.inr (Or.inr ⟨hslot.readable hr, hsep_sd⟩)
      · rcases hdl with rfl | ⟨dlb, dloff, dlen, rfl, htc, hm0, herr, hrd, hsep_ds, hdp⟩
        · exact Or.inl rfl
        · rcases htc with ⟨_, _, dlblk, hptr_dl, hb_dl, hp_dl, hin_dl, hal_dl⟩
          cases hptr_dl
          have hdl_not := hslot.not_mem_of_some hb_dl
          have htc' : TypedCell prog.tags _ (.ptr dlb dloff) (.int .u64) :=
            ⟨dlb, dloff, dlblk, rfl, hb_dl, hp_dl, hin_dl, hal_dl⟩
          refine Or.inr ⟨dlb, dloff, dlen, rfl, hslot.typedCell htc', hm0, herr,
            by rw [readU64?_congr_block (hslot.agree dlb hdl_not)]; exact hrd, hsep_ds, ?_⟩
          rcases hdp with rfl | ⟨hsep, hcond⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨hsep, ?_⟩
            by_cases hd0 : dlen = 0
            · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
              exact hslot.readable hcond
            · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
              simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
              exact ⟨hslot.writable hcond.1, hcond.2⟩)
    (fun hslot hpre_c ⟨_, _, dest, destLen, source, sourceLen, level, r, hargs, _, heff, _⟩ => by
      rcases hpre_c with ⟨_, dest', destLen', source', sourceLen', level', hargs', _, _, _, hdl_c⟩
      rw [hargs'] at hargs
      cases hargs
      refine heff.post_stack (fun b hb => ⟨touchesBlock_nil b, ?_, id⟩)
      rintro (hdlb | ⟨dlen, hrd_m, hdpos, hdb⟩)
      · rcases hdl_c with rfl | ⟨dlb, dloff, _, rfl, htc, _⟩
        · simp [PtrBlock] at hdlb
        · simp only [PtrBlock, Option.some.injEq] at hdlb; subst hdlb
          rcases htc with ⟨_, _, _, hptr, hb_c, _⟩; cases hptr
          exact hslot.not_mem_of_some hb_c hb
      · rcases hdl_c with rfl | ⟨dlb, dloff, dlen_c, rfl, htc, _, _, hrd_c, _, hdp⟩
        · simp [readU64?] at hrd_m
        · obtain ⟨_, _, _, hptr_dl, hb_c, _⟩ := htc
          cases hptr_dl
          have hdl_not := hslot.not_mem_of_some hb_c
          rw [readU64?_congr_block (hslot.agree dlb hdl_not), hrd_c, Option.some.injEq] at hrd_m
          subst hrd_m
          rcases hdp with rfl | ⟨_, hcond⟩
          · simp [PtrBlock] at hdb
          · have hne0 : (dlen_c == 0) = false := beq_false_of_ne (by omega)
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond
            rcases hcond.1 with ⟨db, doff, _, rfl, hdb_c, _⟩
            simp only [PtrBlock, Option.some.injEq] at hdb; subst hdb
            exact hslot.not_mem_of_some hdb_c hb)
    (fun hslot hpre_c ⟨hos, hlib_a, dest, destLen, source, sourceLen, level, r, hargs, hret, heff, hrd⟩ => by
      rcases hpre_c with ⟨hlib_c, dest', destLen', source', sourceLen', level', hargs', _, _, _, hdl_c⟩
      rw [hargs'] at hargs
      cases hargs
      have heff_d := heff.post_drop hslot (fun _ _ hf => hf)
      refine ⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a,
        dest, destLen, source, sourceLen, level, r, hargs', hret, ?_, ?_⟩
      · refine heff_d.mono (fun _ _ h => h) (fun _ h => h) (fun b hb => ?_) (fun _ h => h)
        rcases hb with h1 | ⟨dlen, hrd_m, hdpos, hdb⟩
        · exact Or.inl h1
        · rcases hdl_c with rfl | ⟨dlb, dloff, _, rfl, htc, _, _, _, _⟩
          · simp [readU64?] at hrd_m
          · obtain ⟨_, _, _, hptr_dl, hb_c, _⟩ := htc
            cases hptr_dl
            have hdl_not := hslot.not_mem_of_some hb_c
            rw [readU64?_congr_block (hslot.agree dlb hdl_not)] at hrd_m
            exact Or.inr ⟨dlen, hrd_m, hdpos, hdb⟩
      · intro dlb dloff dlen hdl hrm_c
        subst hdl
        rcases hdl_c with hnull | ⟨dlb', dloff', _, hptr, htc, _⟩
        · cases hnull
        · injection hptr with h1 h2; subst h1; subst h2
          obtain ⟨_, _, _, hptr2, hb_c, _⟩ := htc
          cases hptr2
          have hdl_not := hslot.not_mem_of_some hb_c
          have hrm_m := (readU64?_congr_block (hslot.agree dlb hdl_not)).trans hrm_c
          obtain ⟨dlen', hrd'⟩ := hrd dlb dloff dlen rfl hrm_m
          exact ⟨dlen', by rw [readU64?_congr_block (dropBlks_blocks_not_mem _ _ hdl_not)]; exact hrd'⟩)
    (compress2_z_vcFn h hd)

/-- Public API safety & bounded termination theorem for `compress2_z`. -/
theorem compress2_z_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Compress.compress2_z_contract := by
  let cs := compress2ZFrozenSpec h hd
  refine cs.spec.to_contractSafe_local h.prog_fns_compress2_z rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_compress2_z
    (by simp [Zlib.Compress.compressTU_fn_compress2_z, Zlib.Compress.compress2_z_contract])
    (fun p hp => by
      simp only [Zlib.Compress.compressTU_fn_compress2_z, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    cs.sym_eq cs.variadic_eq cs.retTy_eq (by rw [cs.paramTys_eq]) ?_ ?_
  · intro v owned m os args hInv hpre hawt hargDisj _
    obtain ⟨dest, destLen, source, sLenVal, lvlVal, rfl, hdt, hdlt, hst, hslt, hlvlt⟩ :=
      argsWellTyped_5 hawt
    simp only [ValHasCTy, CTy.unqual] at hdt hdlt hst hslt hlvlt
    rcases hslt with ⟨sourceLen, rfl⟩
    rcases hlvlt with ⟨level, rfl⟩
    dsimp only [Zlib.Compress.compress2_z_contract] at hpre
    rcases hpre with ⟨⟨hdl_opt, _⟩, hsep_dd_c, hsep_sd_c, hsep_ds_c, hsrc_c, hdl_c⟩
    have hsz_zs : sizeofTy prog.tags (.int .u64) = 8 := sizeofTy_u64_alias prog.tags (.int .u64) rfl
    rw [hsz_zs] at hsep_dd_c hsep_sd_c
    rw [cs.pre_eq]
    refine ⟨hInv.toLibGlobalsOk, dest, destLen, source, sourceLen, level, rfl, hdt, hst, ?_, ?_⟩
    · rcases hsrc_c with h0 | hnull | ⟨hr, _⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hnull)
      · exact Or.inr (Or.inr ⟨hr, hsep_sd_c⟩)
    · rcases hdl_c with rfl | ⟨dlen, hrd, hdest_c⟩
      · exact Or.inl rfl
      · rcases hdl_opt with hnull | htc
        · cases hnull; simp [readU64?] at hrd
        · rcases htc with ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩
          have hsep_dd : SeparatedSlices dest dlen (.ptr dlb dloff) 8 := by
            rcases hsep_dd_c with hnull | ⟨dlen1, hrd1, hsep⟩
            · cases hnull
            · rw [hrd, Option.some.injEq] at hrd1; subst hrd1; exact hsep
          have hsep_ds : SeparatedSlices dest dlen source sourceLen.toNat := by
            rcases hsep_ds_c with hnull | ⟨dlen2, hrd2, hsep⟩
            · cases hnull
            · rw [hrd, Option.some.injEq] at hrd2; subst hrd2; exact hsep
          have hdl_ne_err : dlb ≠ os0.errnoBlk := by
            have hdisj := hargDisj (.ptr dlb dloff) (by simp) dlb rfl
            rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
          have hdl_m0 : (m0.blocks dlb).isNone = true := by
            cases hm0 : m0.blocks dlb with
            | none => rfl
            | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdl_b hdl_p dlb (by simp [hm0]) hdl_ne_err rfl)
          refine Or.inr ⟨dlb, dloff, dlen, rfl, ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩,
            hdl_m0, hdl_ne_err, hrd, hsep_ds, ?_⟩
          rcases hdest_c with rfl | ⟨_, hcond⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨hsep_dd, ?_⟩
            by_cases hd0 : dlen = 0
            · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
              exact hcond
            · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
              simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
              refine ⟨hcond, fun db doff hdp => ?_⟩
              subst hdp
              rcases hcond with ⟨_, _, dblk, hptr_d, hdb_b, hdb_p, _⟩
              cases hptr_d
              have hdb_ne_err : db ≠ os0.errnoBlk := by
                have hdisj := hargDisj (.ptr db doff) (by simp) db rfl
                rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
              have hdb_m0 : (m0.blocks db).isNone = true := by
                cases hm0 : m0.blocks db with
                | none => rfl
                | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdb_b hdb_p db (by simp [hm0]) hdb_ne_err rfl)
              exact ⟨hdb_m0, hdb_ne_err⟩
  · intro v owned m os args ret m' os' hInv hpre hawt hargDisj hmodStream hpost
    obtain ⟨dest, destLen, source, sLenVal, lvlVal, rfl, hdt, hdlt, hst, hslt, hlvlt⟩ :=
      argsWellTyped_5 hawt
    simp only [ValHasCTy, CTy.unqual] at hdt hdlt hst hslt hlvlt
    rcases hslt with ⟨sourceLen, rfl⟩
    rcases hlvlt with ⟨level, rfl⟩
    dsimp only [Zlib.Compress.compress2_z_contract] at hpre
    rcases hpre with ⟨⟨hdl_opt, hdl_own⟩, _, _, _, _, hdl_c⟩
    rw [cs.post_eq] at hpost
    rcases hpost with ⟨hos, _, dest', destLen', source', sourceLen', level', r, hargs, hret, heff, _⟩
    subst hos; subst hret
    injection hargs with h1 hr1; subst h1
    injection hr1 with h2 hr2; subst h2
    injection hr2 with h3 hr3; subst h3
    let mb : BlockId → Prop := fun b => PtrBlock destLen = some b ∨
      (∃ dlen, readU64? m destLen = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b)
    have hmb_writes : ∀ b, mb b → Zlib.Spec.writes [dest, destLen] b := by
      intro b hmb
      rcases hmb with hdl | ⟨_, _, _, hd⟩
      · exact ⟨destLen, by simp, hdl⟩
      · exact ⟨dest, by simp, hd⟩
    have hmb_no_own : ∀ b, mb b → ¬ owned b := by
      intro b hmb
      rcases hmb with hdl | ⟨dlen, hrd, hdpos, hd⟩
      · exact hdl_own b hdl
      · rcases hdl_c with rfl | ⟨dlen', hrd', hdest_c⟩
        · simp [readU64?] at hrd
        · rcases hdest_c with rfl | ⟨hdest_own, _⟩
          · simp [PtrBlock] at hd
          · exact hdest_own b hd
    have hmb_rw : ∀ b, mb b → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw ∧
        (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
      intro b hmb
      rcases hmb with hdl | ⟨dlen, hrd, hdpos, hd⟩
      · rcases hdl_opt with rfl | ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, _⟩
        · simp [PtrBlock] at hdl
        · simp only [PtrBlock, Option.some.injEq] at hdl; subst hdl
          have hne_err : dlb ≠ os0.errnoBlk := by
            have hdisj := hargDisj (.ptr dlb dloff) (by simp) dlb rfl
            rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
          have hm0_n : (m0.blocks dlb).isNone = true := by
            cases hm0 : m0.blocks dlb with
            | none => rfl
            | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdl_b hdl_p dlb (by simp [hm0]) hne_err rfl)
          exact ⟨dlblk, hdl_b, hdl_p, hm0_n, hne_err⟩
      · rcases hdl_c with rfl | ⟨dlen', hrd', hdest_c⟩
        · simp [readU64?] at hrd
        · rw [hrd', Option.some.injEq] at hrd; subst hrd
          rcases hdest_c with rfl | ⟨_, hcond⟩
          · simp [PtrBlock] at hd
          · have hne0 : (dlen' == 0) = false := beq_false_of_ne (by omega)
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond
            rcases hcond with ⟨db, doff, dblk, rfl, hdb_b, hdb_p, _⟩
            simp only [PtrBlock, Option.some.injEq] at hd; subst hd
            have hne_err : db ≠ os0.errnoBlk := by
              have hdisj := hargDisj (.ptr db doff) (by simp) db rfl
              rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
            have hm0_n : (m0.blocks db).isNone = true := by
              cases hm0 : m0.blocks db with
              | none => rfl
              | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdb_b hdb_p db (by simp [hm0]) hne_err rfl)
            exact ⟨dblk, hdb_b, hdb_p, hm0_n, hne_err⟩
    have hno_stream : ∀ b k, (b, k) ∈ v.streams → ¬ Zlib.Spec.writes [dest, destLen] b := by
      intro b k hmem hw
      have hbad := hmodStream b k hmem hw
      simp [Zlib.Compress.compress2_z_contract, Zlib.Compress.compressTU_fn_compress2_z,
        CTy.unqual] at hbad
    have hInv' := compress_localEffect_to_ZlibInv hInv heff hmb_writes hmb_no_own hmb_rw hno_stream
    refine ⟨.int .i32 r, ?_, [], mb, (fun _ => False), (fun _ => False), owned, v,
      heff.to_osLocalEffect,
      fun b _ hm => by
        rcases hm with ht | hmb | hf
        · exact False.elim (touchesBlock_nil b ht)
        · exact Or.inr (Or.inr (Or.inl (hmb_writes b hmb)))
        · exact False.elim hf,
      fun _ hf => False.elim hf,
      fun _ h => Or.inl h,
      by dsimp [Zlib.Compress.compress2_z_contract],
      hInv'⟩
    simp [Zlib.Compress.compressTU_fn_compress2_z, CTy.isVoid, CTy.unqual,
      Sem.castVal, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]

/-! ## 5. `compress2`: Pre/Post, VCGen Proof, `FrozenCallSpec`, and `ContractSafe` -/

def Compress2Pre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (dest : Val) (dlb : BlockId) (dloff : Int64) (dlen : Nat) (source : Val) (sourceLen : BitVec 64) (level : BitVec 32),
    args = [dest, .ptr dlb dloff, source, .int .u64 sourceLen, .int .i32 level] ∧
    (dest = .null ∨ ∃ db doff, dest = .ptr db doff) ∧
    (source = .null ∨ ∃ sb soff, source = .ptr sb soff) ∧
    TypedCell prog.tags m (.ptr dlb dloff) (.int .u64) ∧
    (m0.blocks dlb).isNone = true ∧ dlb ≠ os0.errnoBlk ∧
    readU64? m (.ptr dlb dloff) = some dlen ∧
    SeparatedSlices dest dlen source sourceLen.toNat ∧
    (sourceLen.toNat = 0 ∨ source = .null ∨
      (Readable m source sourceLen.toNat ∧ SeparatedSlices source sourceLen.toNat (.ptr dlb dloff) 8)) ∧
    (dest = .null ∨
      (SeparatedSlices dest dlen (.ptr dlb dloff) 8 ∧
        if dlen == 0 then Readable m dest 0
        else Writable m dest dlen ∧
          (∀ db doff, dest = .ptr db doff → (m0.blocks db).isNone = true ∧ db ≠ os0.errnoBlk)))

def Compress2Post (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (dest destLen source : Val) (sourceLen : BitVec 64) (level r : BitVec 32),
    args = [dest, destLen, source, .int .u64 sourceLen, .int .i32 level] ∧
    ret = .int .i32 r ∧
    LocalEffect m m' os os' []
      (fun b => PtrBlock destLen = some b ∨
        (∃ dlen, readU64? m destLen = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b))
      (fun _ => False) (fun _ => False)

private def compress2Ann : AnnStmt :=
  annotateCStmt { stkVars := ["got"] } Zlib.Compress.compressTU_fn_compress2.body

private theorem compress2Ann_erase :
    compress2Ann.erase = Zlib.Compress.compressTU_fn_compress2.body :=
  erase_annotateCStmt _ _

private theorem compress2_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    let c2z := compress2ZFrozenSpec h hd
    let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
      SpecEnv.insert (fun _ => none) c2z.spec
    vcFn prog Zlib.Spec.zlibPointerConfig specs Zlib.Compress.compressTU_fn_compress2
      compress2Ann
      (Compress2Pre prog gEnv m0 os0) (Compress2Post prog gEnv m0 os0) := by
  intro c2z specs m os args _ _ hpre
  rcases hpre with ⟨hlib0, dest, dlb, dloff, dlen, source, sourceLen, level, rfl,
    hdest_ty, hsrc_ty, hdl_tc, hdl_m0, hdl_err, hdl_rd, hsep_ds, hsrc_pre, hdest_pre⟩
  obtain ⟨dlenBv, hdl_rv, hdlen_eq⟩ :=
    readU64?_to_readVal (tags := prog.tags) (ty := uLongfCTy) rfl hdl_rd
  dsimp only [compress2Ann, Zlib.Compress.compressTU_fn_compress2,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.contains, List.elem, List.zip, List.zipWith, List.take,
    List.reverse, List.reverseAux, List.map, List.length, String.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  vc_unfold_to_loop
  -- `int ret;`
  refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ?_⟩
  -- `z_size_t got = *destLen;` (`stackDecl` with expr initializer)
  refine ⟨by decide, ?_⟩
  vc_unfold_to_loop
  rcases hdl_tc with ⟨_, _, dlblk, hptr_dl, hdl_b, hdl_p, hdl_in, hdl_al⟩
  cases hptr_dl
  refine ⟨rfl, ⟨dlblk, hdl_b⟩, ?_⟩
  rw [hdl_rv]
  vc_unfold_to_loop
  have hcast_dlen : ∀ K, K (.int .u64 dlenBv) zSizeTCTy → vcCast m zSizeTCTy (.int .u64 dlenBv) K := by
    intro K hK
    rw [vcCast_int (k := .u64) (bv := dlenBv)]
    simpa [vcPureCast?, zSizeTCTy, CTy.intKind?, CTy.isVoid, CTy.unqual,
      Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat] using hK
  apply hcast_dlen
  have hsz8 : max 1 (sizeofTy prog.tags zSizeTCTy) < ptrDiffLimit := by
    rw [sizeofTy_u64_alias prog.tags zSizeTCTy rfl]; decide
  have hal8 : 0 < max 1 (alignofTy prog.tags zSizeTCTy) := by
    rw [alignofTy_u64_alias prog.tags zSizeTCTy rfl]; decide
  have hvt_got : ValScalarTyped zSizeTCTy (.int .u64 dlenBv) := ⟨dlenBv, rfl⟩
  refine ⟨hsz8, hal8, hvt_got, fun gotBid hle_got baseGot hba_got => ?_⟩
  let m_g1 := allocAt m gotBid hle_got (max 1 (sizeofTy prog.tags zSizeTCTy))
    (max 1 (alignofTy prog.tags zSizeTCTy)) .rw .stack baseGot (fun _ => .undef)
    hsz8 hal8 hba_got
  have hgot_fresh : (m0.blocks gotBid).isNone = true ∧ gotBid ≠ os0.errnoBlk :=
    m0_fresh_of_ge_nextBlock hlib0 hle_got
  have hgot_tc1 : TypedCell prog.tags m_g1 (.ptr gotBid 0) (.int .u64) := by
    have hblk := allocAt_blocks_eq m gotBid hle_got (max 1 (sizeofTy prog.tags zSizeTCTy))
      (max 1 (alignofTy prog.tags zSizeTCTy)) .rw .stack baseGot (fun _ => .undef) hsz8 hal8 hba_got
    have hsz_e : sizeofTy prog.tags zSizeTCTy = 8 := sizeofTy_u64_alias prog.tags zSizeTCTy rfl
    have hal_e : alignofTy prog.tags zSizeTCTy = 8 := alignofTy_u64_alias prog.tags zSizeTCTy rfl
    have hsz_u : sizeofTy prog.tags (.int .u64) = 8 := sizeofTy_u64_alias prog.tags (.int .u64) rfl
    have hal_u : alignofTy prog.tags (.int .u64) = 8 := alignofTy_u64_alias prog.tags (.int .u64) rfl
    refine ⟨gotBid, 0, _, rfl, hblk, rfl, ?_, ?_⟩
    · rw [hsz_u, inBounds_iff]; simp [hsz_e]
    · rw [hal_u, isAligned_iff]
      refine ⟨by decide, by decide, ?_⟩
      simp only [Int64.toInt_zero, Int.toNat_zero, Nat.add_zero]
      simpa [hal_e] using hba_got
  obtain ⟨m_g2, hwr_got, hrd_got, hgot_tc2, hmut_got⟩ :=
    writeVal_u64_of_typedCell (tags := prog.tags) (ty := zSizeTCTy) (bv := dlenBv) rfl rfl hgot_tc1
  have hwr_got_match : ∀ (P : Mem → Prop), P m_g2 →
      (match Sem.writeVal m_g1 gotBid 0 zSizeTCTy (.int .u64 dlenBv) with | none => False | some m2 => P m2) :=
    fun P hP => by rw [hwr_got]; exact hP
  apply hwr_got_match
  have hgot_agree : ∀ b, b ≠ gotBid → m_g2.blocks b = m.blocks b := fun b hne =>
    (hmut_got.2.1 b hne).trans (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne)
  have hgot_next : m_g2.nextBlock = gotBid + 1 := by
    have h1 := allocAt_nextBlock m gotBid hle_got (max 1 (sizeofTy prog.tags zSizeTCTy))
      (max 1 (alignofTy prog.tags zSizeTCTy)) .rw .stack baseGot (fun _ => .undef) hsz8 hal8 hba_got
    have h2 : m_g2.nextBlock = m_g1.nextBlock := writeVal_nextBlock hwr_got
    exact h2.trans h1
  have hlib_g2 : LibGlobalsOk prog gEnv m0 os0 m_g2 os :=
    libGlobalsOk_of_memMutRange (libGlobalsOk_of_allocAt hle_got hlib0) hmut_got hgot_fresh.1 hgot_fresh.2
  have hgot_rd : readU64? m_g2 (.ptr gotBid 0) = some dlen := by
    rw [← hdlen_eq]; exact readVal_u64_to_readU64? rfl hrd_got
  -- `ret = compress2_z(dest, &got, source, sourceLen, level);`
  vc_unfold_to_loop
  have hlu_c2z : (prog.fnStatics "compress2" ++ prog.globalEnv).lookup "compress2_z" = none :=
    baseEnv_lookup_none h h.prog_fnStatics_compress2 (by decide)
  have henum_c2z : Sem.enumConst? prog.tags "compress2_z" = none :=
    enumConst_prog_none h "compress2_z" (by decide)
  have hproto_c2z := h.prog_fnProtos_compress2_z
  have hspec_c2z : specs.toContracts "compress2_z" = some c2z.spec.toCallContract := by
    simp [specs, SpecEnv.toContracts, c2z.sym_eq, SpecEnv.insert, Zlib.Compress.compressTU_fn_compress2_z]
  dsimp only [vcVarCont, List.lookup]
  rw [hlu_c2z, henum_c2z, hproto_c2z]
  dsimp only [CTy.unqual]
  rw [hspec_c2z]
  refine ⟨c2z.sym_eq, by rw [c2z.retTy_eq]; rfl, by rw [c2z.paramTys_eq]; rfl, c2z.variadic_eq.symm, ?_⟩
  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
  refine ⟨by rcases hdest_ty with rfl | ⟨_, _, rfl⟩ <;> simp,
    by rcases hsrc_ty with rfl | ⟨_, _, rfl⟩ <;> simp,
    by rintro ⟨⟩, by rintro ⟨⟩, ?_⟩
  have hco_c2z : Sem.coerceCallArgs m_g2 c2z.spec.paramTys c2z.spec.variadic
      [(dest, .ptr bytefCTy), (.ptr gotBid 0, .ptr zSizeTCTy),
       (source, .ptr (.const_ bytefCTy)), (.int .u64 sourceLen, .int .u64),
       (.int .i32 level, .int .i32)] =
      some [dest, .ptr gotBid 0, source, .int .u64 sourceLen, .int .i32 level] := by
    rw [c2z.paramTys_eq, c2z.variadic_eq]
    unfold Sem.coerceCallArgs
    rcases hdest_ty with rfl | ⟨db, doff, rfl⟩ <;> rcases hsrc_ty with rfl | ⟨sb, soff, rfl⟩ <;>
      simp [Zlib.Compress.compressTU_fn_compress2_z, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_natCast,
        BitVec.ofNat_toNat, BitVec.ofInt_toInt]
  have hco_c2z_match : ∀ (P : List Val → Prop),
      P [dest, .ptr gotBid 0, source, .int .u64 sourceLen, .int .i32 level] →
      (match Sem.coerceCallArgs m_g2 c2z.spec.paramTys c2z.spec.variadic
          [(dest, .ptr bytefCTy), (.ptr gotBid 0, .ptr zSizeTCTy),
           (source, .ptr (.const_ bytefCTy)), (.int .u64 sourceLen, .int .u64),
           (.int .i32 level, .int .i32)] with | some coerced => P coerced | none => False) :=
    fun P hP => by rw [hco_c2z]; exact hP
  apply hco_c2z_match
  -- Discharge `Compress2ZPre` at `m_g2`
  have hc2z_pre : c2z.spec.pre m_g2 os
      [dest, .ptr gotBid 0, source, .int .u64 sourceLen, .int .i32 level] := by
    rw [c2z.pre_eq]
    refine ⟨hlib_g2, dest, .ptr gotBid 0, source, sourceLen, level, rfl, hdest_ty, hsrc_ty, ?_, ?_⟩
    · rcases hsrc_pre with h0 | hnull | ⟨hr, _⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hnull)
      · rcases hr with ⟨sb, soff, sblk, rfl, hsb_m, hin_s, hby_s⟩
        have hsb_ne_got : sb ≠ gotBid :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hsb_m) hle_got)
        refine Or.inr (Or.inr ⟨⟨sb, soff, sblk, rfl, (hgot_agree sb hsb_ne_got).trans hsb_m, hin_s, hby_s⟩,
          separatedSlices_of_ptrBlock_ne (by simp [PtrBlock, hsb_ne_got])⟩)
    · refine Or.inr ⟨gotBid, 0, dlen, rfl, hgot_tc2, hgot_fresh.1, hgot_fresh.2, hgot_rd, hsep_ds, ?_⟩
      rcases hdest_pre with rfl | ⟨_, hcond⟩
      · exact Or.inl rfl
      · right
        by_cases hd0 : dlen = 0
        · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
          rcases hcond with ⟨db, doff, dblk, rfl, hdb_m, hin_d, hby_d⟩
          have hdb_ne_got : db ≠ gotBid :=
            Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdb_m) hle_got)
          refine ⟨separatedSlices_of_ptrBlock_ne (by simp [PtrBlock, hdb_ne_got]),
            ⟨db, doff, dblk, rfl, (hgot_agree db hdb_ne_got).trans hdb_m, hin_d, hby_d⟩⟩
        · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
          rcases hcond.1 with ⟨db, doff, dblk, rfl, hdb_m, hp_d, hin_d⟩
          have hdb_ne_got : db ≠ gotBid :=
            Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdb_m) hle_got)
          refine ⟨separatedSlices_of_ptrBlock_ne (by simp [PtrBlock, hdb_ne_got]),
            ⟨db, doff, dblk, rfl, (hgot_agree db hdb_ne_got).trans hdb_m, hp_d, hin_d⟩, hcond.2⟩
  refine ⟨hc2z_pre, fun rv_c2z m_3 os_3 hc2z_post => ?_⟩
  rw [c2z.post_eq] at hc2z_post
  rcases hc2z_post with ⟨hos_3, hlib_3, dest', got', source', slen', lvl', retBv, hargs3, hret3, heff_3, hgot_rd3⟩
  subst os_3; subst hret3
  injection hargs3 with h1 hr1; subst h1
  injection hr1 with h2 hr2; subst h2
  injection hr2 with h3 hr3; subst h3
  obtain ⟨dlen', hgot_u64_3⟩ := hgot_rd3 gotBid 0 dlen rfl hgot_rd
  obtain ⟨gotBv', hgot_rv3, _⟩ :=
    readU64?_to_readVal (tags := prog.tags) (ty := zSizeTCTy) rfl hgot_u64_3
  have hgot_blk3 : ∃ blk, m_3.blocks gotBid = some blk := by
    cases hb : m_3.blocks gotBid with
    | none => unfold Sem.readVal at hgot_rv3; simp [CTy.unqual, hb] at hgot_rv3
    | some blk => exact ⟨blk, rfl⟩
  -- Finish `ret = compress2_z(...)` assignment, then `*destLen = (uLong)got; return ret;`
  have hcast_ret : ∀ m_c K, K (.int .i32 retBv) (.int .i32) → vcCast m_c (.int .i32) (.int .i32 retBv) K := by
    intro m_c K hK
    rw [vcCast_int (k := .i32) (bv := retBv)]
    simpa [vcPureCast?, CTy.intKind?, CTy.isVoid, CTy.unqual,
      Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt] using hK
  apply hcast_ret
  refine ⟨⟨retBv, rfl⟩, fun v' hv' => ?_⟩
  subst v'
  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
  unfold vcReadHeapPlace; dsimp only
  refine ⟨rfl, hgot_blk3, by rintro _ ⟨⟩, ?_⟩
  have hgot_rv3_match : ∀ (P : Val → Prop), P (.int .u64 gotBv') →
      (match Sem.readVal prog.tags m_3 gotBid 0 zSizeTCTy with | some rv => P rv | none => False) :=
    fun P hP => by rw [hgot_rv3]; exact hP
  apply hgot_rv3_match
  -- `destLen` (`dlb`) keeps its block metadata across `allocAt gotBid` and `compress2_z`
  have hdl_ne_got : dlb ≠ gotBid :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdl_b) hle_got)
  have hdl_tc_g2 : TypedCell prog.tags m_g2 (.ptr dlb dloff) (.int .u64) :=
    typedCell_of_blocks_eq ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩ (hgot_agree dlb hdl_ne_got)
  have hdl_tc_3 : TypedCell prog.tags m_3 (.ptr dlb dloff) (.int .u64) :=
    typedCell_of_localEffect_noFree hdl_tc_g2 heff_3
  have ⟨_, _, dlblk3, hptr_dl3, hdl_b3, _⟩ := hdl_tc_3
  cases hptr_dl3
  obtain ⟨m_4, hwr_dl4, _, _, hmut_dl4⟩ :=
    writeVal_u64_of_typedCell (tags := prog.tags) (ty := uLongfCTy) (bv := gotBv') rfl rfl hdl_tc_3
  have hcast_u64 : ∀ (ty : CTy) (_ : ty.unqual = .int .u64) K,
      K (.int .u64 gotBv') ty → vcCast m_3 ty (.int .u64 gotBv') K := by
    intro ty hty K hK
    rw [vcCast_int (k := .u64) (bv := gotBv')]
    simpa [vcPureCast?, hty, CTy.intKind?, CTy.isVoid, CTy.unqual,
      Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat] using hK
  apply hcast_u64 _ rfl
  unfold vcAssignPlaceFinish; dsimp only
  refine ⟨⟨dlblk3, hdl_b3⟩, by rintro _ ⟨⟩, ?_⟩
  apply hcast_u64 _ rfl
  refine ⟨⟨gotBv', rfl⟩, ?_⟩
  have hwr_dl4_match : ∀ (P : Mem → Prop), P m_4 →
      (match Sem.writeVal m_3 dlb dloff uLongfCTy (.int .u64 gotBv') with | some m' => P m' | none => False) :=
    fun P hP => by rw [hwr_dl4]; exact hP
  apply hwr_dl4_match
  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
  refine ⟨by rintro ⟨⟩, ?_⟩
  apply hcast_ret
  have hlib_4 : LibGlobalsOk prog gEnv m0 os0 m_4 os :=
    libGlobalsOk_of_memMutRange hlib_3 hmut_dl4 hdl_m0 hdl_err
  have hdl_some_3 : (m_3.blocks dlb).isSome = true := by rw [hdl_b3]; rfl
  have heff_g2_4 : LocalEffect m_g2 m_4 os os []
      (fun b => b = gotBid ∨ (PtrBlock (.ptr dlb dloff) = some b ∨
        (∃ dlen_0, readU64? m (.ptr dlb dloff) = some dlen_0 ∧ dlen_0 > 0 ∧ PtrBlock dest = some b)))
      (fun _ => False) (fun _ => False) :=
    localEffect_trans_mb heff_3
      (localEffect_of_memMutRange_mb hmut_dl4 hdl_some_3 (Or.inr (Or.inl rfl)))
      (fun _ _ h => by
        rcases h with (hg | ⟨dl', hrd_g, hdp, hpd⟩) | h2
        · simp only [PtrBlock, Option.some.injEq] at hg; exact Or.inl hg.symm
        · rw [hgot_rd, Option.some.injEq] at hrd_g; subst dl'
          exact Or.inr (Or.inr ⟨dlen, hdl_rd, hdp, hpd⟩)
        · exact h2)
      (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h) (fun _ => by simp)
  have hgot_stk_kind : ∃ blk, m_g2.blocks gotBid = some blk ∧ blk.kind = .stack := by
    obtain ⟨blk', hb', hmeta, _⟩ := hmut_got.2.2 _ (allocAt_blocks_eq m gotBid hle_got
      (max 1 (sizeofTy prog.tags zSizeTCTy)) (max 1 (alignofTy prog.tags zSizeTCTy))
      .rw .stack baseGot (fun _ => .undef) hsz8 hal8 hba_got)
    exact ⟨blk', hb', hmeta.2.2.2.1⟩
  have heff_fin := localEffect_drop_fresh_stack_block hle_got hgot_next hgot_agree hgot_stk_kind heff_g2_4
  exact ⟨rfl, libGlobalsOk_of_freeStack_fresh hlib_4 hgot_fresh.1 hgot_fresh.2,
    dest, .ptr dlb dloff, source, sourceLen, level, retBv, rfl, rfl, heff_fin⟩

/-- Modular terminating `FrozenCallSpec` for `compress2`. -/
noncomputable def compress2FrozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Compress.compressTU_fn_compress2
      (Compress2Pre prog gEnv m0 os0) (Compress2Post prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local
    (SpecEnv.insert (fun _ => none) (compress2ZFrozenSpec h hd).spec)
    Zlib.Compress.compressTU_fn_compress2
    compress2Ann
    (Compress2Pre prog gEnv m0 os0) (Compress2Post prog gEnv m0 os0)
    h.prog_fns_compress2
    compress2Ann_erase
    (fun p hp => by
      simp only [Zlib.Compress.compressTU_fn_compress2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
    (Or.inl (by decide))
    (fun hle hblks ⟨hos, hlib, dest, destLen, source, sourceLen, level, r, hargs, hret, heff⟩ =>
      ⟨hos, libGlobalsOk_of_blocks_eq hlib hblks, dest, destLen, source, sourceLen, level, r,
        hargs, hret, heff.post_ext hle hblks⟩)
    (fun hslot ⟨hlib, dest, dlb, dloff, dlen, source, sourceLen, level, hargs, hdt, hst,
        htc, hm0, herr, hrd, hsep_ds, hsrc, hdp⟩ => by
      rcases htc with ⟨_, _, dlblk, hptr_dl, hb_dl, hp_dl, hin_dl, hal_dl⟩
      cases hptr_dl
      have hdl_not := hslot.not_mem_of_some hb_dl
      have htc' : TypedCell prog.tags _ (.ptr dlb dloff) (.int .u64) :=
        ⟨dlb, dloff, dlblk, rfl, hb_dl, hp_dl, hin_dl, hal_dl⟩
      refine ⟨hslot.libGlobalsOk hlib, dest, dlb, dloff, dlen, source, sourceLen, level, hargs,
        hdt, hst, hslot.typedCell htc', hm0, herr,
        by rw [readU64?_congr_block (hslot.agree dlb hdl_not)]; exact hrd, hsep_ds, ?_, ?_⟩
      · rcases hsrc with h0 | hnull | ⟨hr, hsep_sd⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hnull)
        · exact Or.inr (Or.inr ⟨hslot.readable hr, hsep_sd⟩)
      · rcases hdp with rfl | ⟨hsep, hcond⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨hsep, ?_⟩
          by_cases hd0 : dlen = 0
          · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
            exact hslot.readable hcond
          · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
            exact ⟨hslot.writable hcond.1, hcond.2⟩)
    (fun hslot hpre_c ⟨_, _, dest, destLen, source, sourceLen, level, r, hargs, _, heff⟩ => by
      rcases hpre_c with ⟨_, dest', dlb, dloff, dlen_c, source', _, _, hargs', _, _, htc, _, _, hrd_c, _, _, hdp⟩
      rw [hargs'] at hargs
      cases hargs
      obtain ⟨_, _, _, hptr_dl, hb_c, _⟩ := htc
      cases hptr_dl
      have hdl_not := hslot.not_mem_of_some hb_c
      refine heff.post_stack (fun b hb => ⟨touchesBlock_nil b, ?_, id⟩)
      rintro (hdlb | ⟨dlen, hrd_m, hdpos, hdb⟩)
      · simp only [PtrBlock, Option.some.injEq] at hdlb; subst hdlb
        exact hdl_not hb
      · rw [readU64?_congr_block (hslot.agree dlb hdl_not), hrd_c, Option.some.injEq] at hrd_m
        subst hrd_m
        rcases hdp with rfl | ⟨_, hcond⟩
        · simp [PtrBlock] at hdb
        · have hne0 : (dlen_c == 0) = false := beq_false_of_ne (by omega)
          simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond
          rcases hcond.1 with ⟨db, doff, _, rfl, hdb_c, _⟩
          simp only [PtrBlock, Option.some.injEq] at hdb; subst hdb
          exact hslot.not_mem_of_some hdb_c hb)
    (fun hslot hpre_c ⟨hos, hlib_a, dest, destLen, source, sourceLen, level, r, hargs, hret, heff⟩ => by
      rcases hpre_c with ⟨hlib_c, dest', dlb, dloff, dlen_c, source', _, _, hargs', _, _, htc, _, _, hrd_c, _, _, _⟩
      rw [hargs'] at hargs
      cases hargs
      obtain ⟨_, _, _, hptr_dl, hb_c, _⟩ := htc
      cases hptr_dl
      have hdl_not := hslot.not_mem_of_some hb_c
      have heff_d := heff.post_drop hslot (fun _ _ hf => hf)
      refine ⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a,
        dest, .ptr dlb dloff, source, sourceLen, level, r, hargs', hret, ?_⟩
      refine heff_d.mono (fun _ _ h => h) (fun _ h => h) (fun b hb => ?_) (fun _ h => h)
      rcases hb with h1 | ⟨dlen, hrd_m, hdpos, hdb⟩
      · exact Or.inl h1
      · rw [readU64?_congr_block (hslot.agree dlb hdl_not)] at hrd_m
        exact Or.inr ⟨dlen, hrd_m, hdpos, hdb⟩)
    (compress2_vcFn h hd)

/-- Public API safety & bounded termination theorem for `compress2`. -/
theorem compress2_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Compress.compress2_contract := by
  let cs := compress2FrozenSpec h hd
  refine cs.spec.to_contractSafe_local h.prog_fns_compress2 rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_compress2
    (by simp [Zlib.Compress.compressTU_fn_compress2, Zlib.Compress.compress2_contract])
    (fun p hp => by
      simp only [Zlib.Compress.compressTU_fn_compress2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    cs.sym_eq cs.variadic_eq cs.retTy_eq (by rw [cs.paramTys_eq]) ?_ ?_
  · intro v owned m os args hInv hpre hawt hargDisj _
    obtain ⟨dest, destLen, source, sLenVal, lvlVal, rfl, hdt, hdlt, hst, hslt, hlvlt⟩ :=
      argsWellTyped_5 hawt
    simp only [ValHasCTy, CTy.unqual] at hdt hdlt hst hslt hlvlt
    rcases hslt with ⟨sourceLen, rfl⟩
    rcases hlvlt with ⟨level, rfl⟩
    dsimp only [Zlib.Compress.compress2_contract] at hpre
    rcases hpre with ⟨⟨htc, _⟩, ⟨dlen1, hrd1, hsep_dd⟩, hsep_sd, ⟨dlen2, hrd2, hsep_ds⟩, hsrc_c, ⟨dlen, hrd, hdest_c⟩⟩
    have hsz_ul : sizeofTy prog.tags (.int .u64) = 8 := sizeofTy_u64_alias prog.tags (.int .u64) rfl
    rw [hsz_ul] at hsep_dd hsep_sd
    rw [hrd, Option.some.injEq] at hrd1 hrd2; subst hrd1 hrd2
    rcases htc with ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩
    have hdl_ne_err : dlb ≠ os0.errnoBlk := by
      have hdisj := hargDisj (.ptr dlb dloff) (by simp) dlb rfl
      rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
    have hdl_m0 : (m0.blocks dlb).isNone = true := by
      cases hm0 : m0.blocks dlb with
      | none => rfl
      | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdl_b hdl_p dlb (by simp [hm0]) hdl_ne_err rfl)
    rw [cs.pre_eq]
    refine ⟨hInv.toLibGlobalsOk, dest, dlb, dloff, dlen, source, sourceLen, level, rfl, hdt, hst,
      ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩, hdl_m0, hdl_ne_err, hrd, hsep_ds, ?_, ?_⟩
    · rcases hsrc_c with h0 | hnull | ⟨hr, _⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hnull)
      · exact Or.inr (Or.inr ⟨hr, hsep_sd⟩)
    · rcases hdest_c with rfl | ⟨_, hcond⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨hsep_dd, ?_⟩
        by_cases hd0 : dlen = 0
        · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
          exact hcond
        · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
          refine ⟨hcond, fun db doff hdp => ?_⟩
          subst hdp
          rcases hcond with ⟨_, _, dblk, hptr_d, hdb_b, hdb_p, _⟩
          cases hptr_d
          have hdb_ne_err : db ≠ os0.errnoBlk := by
            have hdisj := hargDisj (.ptr db doff) (by simp) db rfl
            rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
          have hdb_m0 : (m0.blocks db).isNone = true := by
            cases hm0 : m0.blocks db with
            | none => rfl
            | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdb_b hdb_p db (by simp [hm0]) hdb_ne_err rfl)
          exact ⟨hdb_m0, hdb_ne_err⟩
  · intro v owned m os args ret m' os' hInv hpre hawt hargDisj hmodStream hpost
    obtain ⟨dest, destLen, source, sLenVal, lvlVal, rfl, hdt, hdlt, hst, hslt, hlvlt⟩ :=
      argsWellTyped_5 hawt
    simp only [ValHasCTy, CTy.unqual] at hdt hdlt hst hslt hlvlt
    rcases hslt with ⟨sourceLen, rfl⟩
    rcases hlvlt with ⟨level, rfl⟩
    dsimp only [Zlib.Compress.compress2_contract] at hpre
    rcases hpre with ⟨⟨htc, hdl_own⟩, _, _, _, _, ⟨dlen0, hrd0, hdest_c⟩⟩
    rw [cs.post_eq] at hpost
    rcases hpost with ⟨hos, _, dest', destLen', source', sourceLen', level', r, hargs, hret, heff⟩
    subst hos; subst hret
    injection hargs with h1 hr1; subst h1
    injection hr1 with h2 hr2; subst h2
    injection hr2 with h3 hr3; subst h3
    let mb : BlockId → Prop := fun b => PtrBlock destLen = some b ∨
      (∃ dlen, readU64? m destLen = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b)
    have hmb_writes : ∀ b, mb b → Zlib.Spec.writes [dest, destLen] b := by
      intro b hmb
      rcases hmb with hdl | ⟨_, _, _, hd⟩
      · exact ⟨destLen, by simp, hdl⟩
      · exact ⟨dest, by simp, hd⟩
    have hmb_no_own : ∀ b, mb b → ¬ owned b := by
      intro b hmb
      rcases hmb with hdl | ⟨_, _, _, hd⟩
      · exact hdl_own b hdl
      · rcases hdest_c with rfl | ⟨hdest_own, _⟩
        · simp [PtrBlock] at hd
        · exact hdest_own b hd
    have hmb_rw : ∀ b, mb b → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw ∧
        (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
      intro b hmb
      rcases hmb with hdl | ⟨dlen, hrd, hdpos, hd⟩
      · rcases htc with ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, _⟩
        simp only [PtrBlock, Option.some.injEq] at hdl; subst hdl
        have hne_err : dlb ≠ os0.errnoBlk := by
          have hdisj := hargDisj (.ptr dlb dloff) (by simp) dlb rfl
          rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
        have hm0_n : (m0.blocks dlb).isNone = true := by
          cases hm0 : m0.blocks dlb with
          | none => rfl
          | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdl_b hdl_p dlb (by simp [hm0]) hne_err rfl)
        exact ⟨dlblk, hdl_b, hdl_p, hm0_n, hne_err⟩
      · rw [hrd0, Option.some.injEq] at hrd; subst hrd
        rcases hdest_c with rfl | ⟨_, hcond⟩
        · simp [PtrBlock] at hd
        · have hne0 : (dlen0 == 0) = false := beq_false_of_ne (by omega)
          simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond
          rcases hcond with ⟨db, doff, dblk, rfl, hdb_b, hdb_p, _⟩
          simp only [PtrBlock, Option.some.injEq] at hd; subst hd
          have hne_err : db ≠ os0.errnoBlk := by
            have hdisj := hargDisj (.ptr db doff) (by simp) db rfl
            rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
          have hm0_n : (m0.blocks db).isNone = true := by
            cases hm0 : m0.blocks db with
            | none => rfl
            | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdb_b hdb_p db (by simp [hm0]) hne_err rfl)
          exact ⟨dblk, hdb_b, hdb_p, hm0_n, hne_err⟩
    have hno_stream : ∀ b k, (b, k) ∈ v.streams → ¬ Zlib.Spec.writes [dest, destLen] b := by
      intro b k hmem hw
      have hbad := hmodStream b k hmem hw
      simp [Zlib.Compress.compress2_contract, Zlib.Compress.compressTU_fn_compress2,
        CTy.unqual] at hbad
    have hInv' := compress_localEffect_to_ZlibInv hInv heff hmb_writes hmb_no_own hmb_rw hno_stream
    refine ⟨.int .i32 r, ?_, [], mb, (fun _ => False), (fun _ => False), owned, v,
      heff.to_osLocalEffect,
      fun b _ hm => by
        rcases hm with ht | hmb | hf
        · exact False.elim (touchesBlock_nil b ht)
        · exact Or.inr (Or.inr (Or.inl (hmb_writes b hmb)))
        · exact False.elim hf,
      fun _ hf => False.elim hf,
      fun _ h => Or.inl h,
      by dsimp [Zlib.Compress.compress2_contract],
      hInv'⟩
    simp [Zlib.Compress.compressTU_fn_compress2, CTy.isVoid, CTy.unqual,
      Sem.castVal, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]

/-! ## 6. `compress_z` -/

private def CompressZPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ (dest destLen source : Val) (sourceLen : BitVec 64),
    args = [dest, destLen, source, .int .u64 sourceLen] ∧
    Compress2ZPre prog gEnv m0 os0 m os
      [dest, destLen, source, .int .u64 sourceLen, .int .i32 (BitVec.ofInt 32 (-1))]

private def CompressZPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ (dest destLen source : Val) (sourceLen : BitVec 64),
    args = [dest, destLen, source, .int .u64 sourceLen] ∧
    Compress2ZPost prog gEnv m0 os0 m os
      [dest, destLen, source, .int .u64 sourceLen, .int .i32 (BitVec.ofInt 32 (-1))] ret m' os'

private theorem compress_z_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    let c2z := compress2ZFrozenSpec h hd
    let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
      SpecEnv.insert (fun _ => none) c2z.spec
    vcFn prog Zlib.Spec.zlibPointerConfig specs Zlib.Compress.compressTU_fn_compress_z
      (AnnStmt.ofCStmt Zlib.Compress.compressTU_fn_compress_z.body)
      (CompressZPre prog gEnv m0 os0) (CompressZPost prog gEnv m0 os0) := by
  intro c2z specs m os args _ _ hpre
  rcases hpre with ⟨dest, destLen, source, sourceLen, rfl, hpre2z⟩
  have ⟨_, _, _, _, _, _, hargs_eq, hdt, hst, _, hdl_p⟩ := hpre2z
  cases hargs_eq
  have hdlt : destLen = .null ∨ ∃ dlb dloff, destLen = .ptr dlb dloff := by
    rcases hdl_p with rfl | ⟨dlb, dloff, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨dlb, dloff, rfl⟩
  dsimp only [Zlib.Compress.compressTU_fn_compress_z, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, AnnStmt.ofCStmtList, fnEntryState, fnEntryPost,
    List.zipWith, List.take, List.reverseAux, List.map, List.length]
  vc_unfold_to_loop
  have hlu : (prog.fnStatics "compress_z" ++ prog.globalEnv).lookup "compress2_z" = none :=
    baseEnv_lookup_none h h.prog_fnStatics_compress_z (by decide)
  have henum : Sem.enumConst? prog.tags "compress2_z" = none :=
    enumConst_prog_none h "compress2_z" (by decide)
  have hproto := h.prog_fnProtos_compress2_z
  have hspec : specs.toContracts "compress2_z" = some c2z.spec.toCallContract := by
    simp [specs, SpecEnv.toContracts, c2z.sym_eq, SpecEnv.insert, Zlib.Compress.compressTU_fn_compress2_z]
  dsimp only [vcVarCont, List.lookup]
  rw [hlu, henum, hproto]
  dsimp only [CTy.unqual]
  rw [hspec]
  refine ⟨c2z.sym_eq, by rw [c2z.retTy_eq]; rfl, by rw [c2z.paramTys_eq]; rfl, c2z.variadic_eq.symm, ?_⟩
  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
  refine ⟨by rcases hdt with rfl | ⟨_, _, rfl⟩ <;> simp,
    by rcases hdlt with rfl | ⟨_, _, rfl⟩ <;> simp,
    by rcases hst with rfl | ⟨_, _, rfl⟩ <;> simp,
    by rintro ⟨⟩, by decide, ?_⟩
  have hco : Sem.coerceCallArgs m c2z.spec.paramTys c2z.spec.variadic
      [(dest, .ptr bytefCTy), (destLen, .ptr zSizeTCTy),
       (source, .ptr (.const_ bytefCTy)), (.int .u64 sourceLen, .int .u64),
       (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32)] =
      some [dest, destLen, source, .int .u64 sourceLen, .int .i32 (BitVec.ofInt 32 (-1))] := by
    rw [c2z.paramTys_eq, c2z.variadic_eq]
    unfold Sem.coerceCallArgs
    rcases hdt with rfl | ⟨_, _, rfl⟩ <;> rcases hdlt with rfl | ⟨_, _, rfl⟩ <;>
      rcases hst with rfl | ⟨_, _, rfl⟩ <;>
      simp [Zlib.Compress.compressTU_fn_compress2_z, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  have hco_match : ∀ (P : List Val → Prop),
      P [dest, destLen, source, .int .u64 sourceLen, .int .i32 (BitVec.ofInt 32 (-1))] →
      (match Sem.coerceCallArgs m c2z.spec.paramTys c2z.spec.variadic
          [(dest, .ptr bytefCTy), (destLen, .ptr zSizeTCTy),
           (source, .ptr (.const_ bytefCTy)), (.int .u64 sourceLen, .int .u64),
           (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32)] with | some coerced => P coerced | none => False) :=
    fun P hP => by rw [hco]; exact hP
  apply hco_match
  refine ⟨by rw [c2z.pre_eq]; exact hpre2z, fun rv m' os' hpost => ?_⟩
  rw [c2z.post_eq] at hpost
  rcases hpost with ⟨hos, hlib', d', dl', s', sl', l', r, hargs', hret', heff', hrd'⟩
  subst hret'
  vc_unfold_to_loop
  exact ⟨dest, destLen, source, sourceLen, rfl, hos, hlib', d', dl', s', sl', l', r, hargs',
    by simp [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt], heff', hrd'⟩

/-- Public API safety & bounded termination theorem for `compress_z`. -/
theorem compress_z_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Compress.compress_z_contract := by
  let c2z := compress2ZFrozenSpec h hd
  let cs : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Compress.compressTU_fn_compress_z
      (CompressZPre prog gEnv m0 os0) (CompressZPost prog gEnv m0 os0) :=
    FrozenCallSpec.of_vcFn_local
      (SpecEnv.insert (fun _ => none) c2z.spec)
      Zlib.Compress.compressTU_fn_compress_z
      (AnnStmt.ofCStmt Zlib.Compress.compressTU_fn_compress_z.body)
      (CompressZPre prog gEnv m0 os0) (CompressZPost prog gEnv m0 os0)
      h.prog_fns_compress_z rfl
      (fun p hp => by
        simp only [Zlib.Compress.compressTU_fn_compress_z, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (Or.inl (by decide))
      (fun hle hblks ⟨dest, destLen, source, sourceLen, hargs, hos, hlib, d', dl', s', sl', l', r, hargs', hret, heff, hrd⟩ =>
        ⟨dest, destLen, source, sourceLen, hargs, hos, libGlobalsOk_of_blocks_eq hlib hblks,
          d', dl', s', sl', l', r, hargs', hret, heff.post_ext hle hblks,
          fun dlb dloff dlen hdl hrm => by
            obtain ⟨dlen', hrd'⟩ := hrd dlb dloff dlen hdl hrm
            exact ⟨dlen', by rw [hdl, readU64?_congr_block (hblks dlb), ← hdl]; exact hrd'⟩⟩)
      (fun hslot ⟨dest, destLen, source, sourceLen, hargs, hpre2z⟩ => by
        refine ⟨dest, destLen, source, sourceLen, hargs, ?_⟩
        rcases hpre2z with ⟨hlib, d', dl', s', sl', l', hargs', hdt, hst, hsrc, hdl⟩
        refine ⟨hslot.libGlobalsOk hlib, d', dl', s', sl', l', hargs', hdt, hst, ?_, ?_⟩
        · rcases hsrc with h0 | hnull | ⟨hr, hsep_sd⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl hnull)
          · exact Or.inr (Or.inr ⟨hslot.readable hr, hsep_sd⟩)
        · rcases hdl with rfl | ⟨dlb, dloff, dlen, rfl, htc, hm0, herr, hrd, hsep_ds, hdp⟩
          · exact Or.inl rfl
          · rcases htc with ⟨_, _, dlblk, hptr_dl, hb_dl, hp_dl, hin_dl, hal_dl⟩
            cases hptr_dl
            have hdl_not := hslot.not_mem_of_some hb_dl
            have htc' : TypedCell prog.tags _ (.ptr dlb dloff) (.int .u64) :=
              ⟨dlb, dloff, dlblk, rfl, hb_dl, hp_dl, hin_dl, hal_dl⟩
            refine Or.inr ⟨dlb, dloff, dlen, rfl, hslot.typedCell htc', hm0, herr,
              by rw [readU64?_congr_block (hslot.agree dlb hdl_not)]; exact hrd, hsep_ds, ?_⟩
            rcases hdp with rfl | ⟨hsep, hcond⟩
            · exact Or.inl rfl
            · refine Or.inr ⟨hsep, ?_⟩
              by_cases hd0 : dlen = 0
              · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
                exact hslot.readable hcond
              · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
                simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
                exact ⟨hslot.writable hcond.1, hcond.2⟩)
      (fun hslot ⟨d1, dl1, s1, sl1, hargs1, hpre2z⟩ ⟨d2, dl2, s2, sl2, hargs2, _, _, d', dl', s', sl', l', r, hargs', _, heff, _⟩ => by
        rw [hargs1] at hargs2
        cases hargs2
        rcases hpre2z with ⟨_, d3, dl3, s3, sl3, l3, hargs3, _, _, _, hdl_c⟩
        rw [hargs3] at hargs'
        cases hargs'
        refine heff.post_stack (fun b hb => ⟨touchesBlock_nil b, ?_, id⟩)
        rintro (hdlb | ⟨dlen, hrd_m, hdpos, hdb⟩)
        · rcases hdl_c with rfl | ⟨dlb, dloff, _, rfl, htc, _⟩
          · simp [PtrBlock] at hdlb
          · simp only [PtrBlock, Option.some.injEq] at hdlb; subst hdlb
            rcases htc with ⟨_, _, _, hptr, hb_c, _⟩; cases hptr; exact hslot.not_mem_of_some hb_c hb
        · rcases hdl_c with rfl | ⟨dlb, dloff, dlen_c, rfl, htc, _, _, hrd_c, _, hdp⟩
          · simp [readU64?] at hrd_m
          · obtain ⟨_, _, _, hptr_dl, hb_c, _⟩ := htc
            cases hptr_dl
            have hdl_not := hslot.not_mem_of_some hb_c
            rw [readU64?_congr_block (hslot.agree dlb hdl_not), hrd_c, Option.some.injEq] at hrd_m
            subst hrd_m
            rcases hdp with rfl | ⟨_, hcond⟩
            · simp [PtrBlock] at hdb
            · have hne0 : (dlen_c == 0) = false := beq_false_of_ne (by omega)
              simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond
              rcases hcond.1 with ⟨db, doff, _, rfl, hdb_c, _⟩
              simp only [PtrBlock, Option.some.injEq] at hdb; subst hdb
              exact hslot.not_mem_of_some hdb_c hb)
      (fun hslot ⟨d1, dl1, s1, sl1, hargs1, hpre2z⟩ ⟨d2, dl2, s2, sl2, hargs2, hos, hlib_a, d', dl', s', sl', l', r, hargs', hret, heff, hrd⟩ => by
        rw [hargs1] at hargs2
        cases hargs2
        rcases hpre2z with ⟨hlib_c, d3, dl3, s3, sl3, l3, hargs3, _, _, _, hdl_c⟩
        rw [hargs3] at hargs'
        cases hargs'
        have heff_d := heff.post_drop hslot (fun _ _ hf => hf)
        refine ⟨d1, dl1, s1, sl1, hargs1, hos, hslot.drop_libGlobalsOk hlib_c hlib_a,
          d', dl', s', sl', l', r, hargs3, hret, ?_, ?_⟩
        · refine heff_d.mono (fun _ _ h => h) (fun _ h => h) (fun b hb => ?_) (fun _ h => h)
          rcases hb with h1 | ⟨dlen, hrd_m, hdpos, hdb⟩
          · exact Or.inl h1
          · rcases hdl_c with rfl | ⟨dlb, dloff, _, rfl, htc, _⟩
            · simp [readU64?] at hrd_m
            · obtain ⟨_, _, _, hptr_dl, hb_c, _⟩ := htc
              cases hptr_dl
              have hdl_not := hslot.not_mem_of_some hb_c
              rw [readU64?_congr_block (hslot.agree dlb hdl_not)] at hrd_m
              exact Or.inr ⟨dlen, hrd_m, hdpos, hdb⟩
        · intro dlb dloff dlen hdl hrm_c
          subst hdl
          rcases hdl_c with hnull | ⟨dlb', dloff', _, hptr, htc, _⟩
          · cases hnull
          · injection hptr with h1 h2; subst h1; subst h2
            obtain ⟨_, _, _, hptr2, hb_c, _⟩ := htc
            cases hptr2
            have hdl_not := hslot.not_mem_of_some hb_c
            have hrm_m := (readU64?_congr_block (hslot.agree dlb hdl_not)).trans hrm_c
            obtain ⟨dlen', hrd'⟩ := hrd dlb dloff dlen rfl hrm_m
            exact ⟨dlen', by rw [readU64?_congr_block (dropBlks_blocks_not_mem _ _ hdl_not)]; exact hrd'⟩)
      (compress_z_vcFn h hd)
  refine cs.spec.to_contractSafe_local h.prog_fns_compress_z rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_compress_z
    (by simp [Zlib.Compress.compressTU_fn_compress_z, Zlib.Compress.compress_z_contract])
    (fun p hp => by
      simp only [Zlib.Compress.compressTU_fn_compress_z, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    cs.sym_eq cs.variadic_eq cs.retTy_eq (by rw [cs.paramTys_eq]) ?_ ?_
  · intro v owned m os args hInv hpre hawt hargDisj _
    obtain ⟨dest, destLen, source, sLenVal, rfl, hdt, hdlt, hst, hslt⟩ := argsWellTyped_4 hawt
    simp only [ValHasCTy, CTy.unqual] at hdt hdlt hst hslt
    rcases hslt with ⟨sourceLen, rfl⟩
    dsimp only [Zlib.Compress.compress_z_contract] at hpre
    rcases hpre with ⟨⟨hdl_opt, _⟩, hsep_dd_c, hsep_sd_c, hsep_ds_c, hsrc_c, hdl_c⟩
    have hsz_zs : sizeofTy prog.tags (.int .u64) = 8 := sizeofTy_u64_alias prog.tags (.int .u64) rfl
    rw [hsz_zs] at hsep_dd_c hsep_sd_c
    rw [cs.pre_eq]
    refine ⟨dest, destLen, source, sourceLen, rfl, hInv.toLibGlobalsOk,
      dest, destLen, source, sourceLen, BitVec.ofInt 32 (-1), rfl, hdt, hst, ?_, ?_⟩
    · rcases hsrc_c with h0 | hnull | ⟨hr, _⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hnull)
      · exact Or.inr (Or.inr ⟨hr, hsep_sd_c⟩)
    · rcases hdl_c with rfl | ⟨dlen, hrd, hdest_c⟩
      · exact Or.inl rfl
      · rcases hdl_opt with hnull | htc
        · cases hnull; simp [readU64?] at hrd
        · rcases htc with ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩
          have hsep_dd : SeparatedSlices dest dlen (.ptr dlb dloff) 8 := by
            rcases hsep_dd_c with hnull | ⟨dlen1, hrd1, hsep⟩
            · cases hnull
            · rw [hrd, Option.some.injEq] at hrd1; subst hrd1; exact hsep
          have hsep_ds : SeparatedSlices dest dlen source sourceLen.toNat := by
            rcases hsep_ds_c with hnull | ⟨dlen2, hrd2, hsep⟩
            · cases hnull
            · rw [hrd, Option.some.injEq] at hrd2; subst hrd2; exact hsep
          have hdl_ne_err : dlb ≠ os0.errnoBlk := by
            have hdisj := hargDisj (.ptr dlb dloff) (by simp) dlb rfl
            rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
          have hdl_m0 : (m0.blocks dlb).isNone = true := by
            cases hm0 : m0.blocks dlb with
            | none => rfl
            | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdl_b hdl_p dlb (by simp [hm0]) hdl_ne_err rfl)
          refine Or.inr ⟨dlb, dloff, dlen, rfl, ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩,
            hdl_m0, hdl_ne_err, hrd, hsep_ds, ?_⟩
          rcases hdest_c with rfl | ⟨_, hcond⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨hsep_dd, ?_⟩
            by_cases hd0 : dlen = 0
            · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
              exact hcond
            · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
              simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
              refine ⟨hcond, fun db doff hdp => ?_⟩
              subst hdp
              rcases hcond with ⟨_, _, dblk, hptr_d, hdb_b, hdb_p, _⟩
              cases hptr_d
              have hdb_ne_err : db ≠ os0.errnoBlk := by
                have hdisj := hargDisj (.ptr db doff) (by simp) db rfl
                rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
              have hdb_m0 : (m0.blocks db).isNone = true := by
                cases hm0 : m0.blocks db with
                | none => rfl
                | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdb_b hdb_p db (by simp [hm0]) hdb_ne_err rfl)
              exact ⟨hdb_m0, hdb_ne_err⟩
  · intro v owned m os args ret m' os' hInv hpre hawt hargDisj hmodStream hpost
    obtain ⟨dest, destLen, source, sLenVal, rfl, hdt, hdlt, hst, hslt⟩ := argsWellTyped_4 hawt
    simp only [ValHasCTy, CTy.unqual] at hdt hdlt hst hslt
    rcases hslt with ⟨sourceLen, rfl⟩
    dsimp only [Zlib.Compress.compress_z_contract] at hpre
    rcases hpre with ⟨⟨hdl_opt, hdl_own⟩, _, _, _, _, hdl_c⟩
    rw [cs.post_eq] at hpost
    rcases hpost with ⟨d1, dl1, s1, sl1, hargs1, hos, _, d', dl', s', sl', l', r, hargs', hret, heff, _⟩
    subst hos; subst hret
    injection hargs1 with h1 hr1; subst h1
    injection hr1 with h2 hr2; subst h2
    injection hargs' with h1' hr1'; subst h1'
    injection hr1' with h2' hr2'; subst h2'
    let mb : BlockId → Prop := fun b => PtrBlock destLen = some b ∨
      (∃ dlen, readU64? m destLen = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b)
    have hmb_writes : ∀ b, mb b → Zlib.Spec.writes [dest, destLen] b := by
      intro b hmb
      rcases hmb with hdl | ⟨_, _, _, hd⟩
      · exact ⟨destLen, by simp, hdl⟩
      · exact ⟨dest, by simp, hd⟩
    have hmb_no_own : ∀ b, mb b → ¬ owned b := by
      intro b hmb
      rcases hmb with hdl | ⟨dlen, hrd, hdpos, hd⟩
      · exact hdl_own b hdl
      · rcases hdl_c with rfl | ⟨dlen', hrd', hdest_c⟩
        · simp [readU64?] at hrd
        · rcases hdest_c with rfl | ⟨hdest_own, _⟩
          · simp [PtrBlock] at hd
          · exact hdest_own b hd
    have hmb_rw : ∀ b, mb b → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw ∧
        (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
      intro b hmb
      rcases hmb with hdl | ⟨dlen, hrd, hdpos, hd⟩
      · rcases hdl_opt with rfl | ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, _⟩
        · simp [PtrBlock] at hdl
        · simp only [PtrBlock, Option.some.injEq] at hdl; subst hdl
          have hne_err : dlb ≠ os0.errnoBlk := by
            have hdisj := hargDisj (.ptr dlb dloff) (by simp) dlb rfl
            rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
          have hm0_n : (m0.blocks dlb).isNone = true := by
            cases hm0 : m0.blocks dlb with
            | none => rfl
            | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdl_b hdl_p dlb (by simp [hm0]) hne_err rfl)
          exact ⟨dlblk, hdl_b, hdl_p, hm0_n, hne_err⟩
      · rcases hdl_c with rfl | ⟨dlen', hrd', hdest_c⟩
        · simp [readU64?] at hrd
        · rw [hrd', Option.some.injEq] at hrd; subst hrd
          rcases hdest_c with rfl | ⟨_, hcond⟩
          · simp [PtrBlock] at hd
          · have hne0 : (dlen' == 0) = false := beq_false_of_ne (by omega)
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond
            rcases hcond with ⟨db, doff, dblk, rfl, hdb_b, hdb_p, _⟩
            simp only [PtrBlock, Option.some.injEq] at hd; subst hd
            have hne_err : db ≠ os0.errnoBlk := by
              have hdisj := hargDisj (.ptr db doff) (by simp) db rfl
              rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
            have hm0_n : (m0.blocks db).isNone = true := by
              cases hm0 : m0.blocks db with
              | none => rfl
              | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdb_b hdb_p db (by simp [hm0]) hne_err rfl)
            exact ⟨dblk, hdb_b, hdb_p, hm0_n, hne_err⟩
    have hno_stream : ∀ b k, (b, k) ∈ v.streams → ¬ Zlib.Spec.writes [dest, destLen] b := by
      intro b k hmem hw
      have hbad := hmodStream b k hmem hw
      simp [Zlib.Compress.compress_z_contract, Zlib.Compress.compressTU_fn_compress_z,
        CTy.unqual] at hbad
    have hInv' := compress_localEffect_to_ZlibInv hInv heff hmb_writes hmb_no_own hmb_rw hno_stream
    refine ⟨.int .i32 r, ?_, [], mb, (fun _ => False), (fun _ => False), owned, v,
      heff.to_osLocalEffect,
      fun b _ hm => by
        rcases hm with ht | hmb | hf
        · exact False.elim (touchesBlock_nil b ht)
        · exact Or.inr (Or.inr (Or.inl (hmb_writes b hmb)))
        · exact False.elim hf,
      fun _ hf => False.elim hf,
      fun _ h => Or.inl h,
      by dsimp [Zlib.Compress.compress_z_contract],
      hInv'⟩
    simp [Zlib.Compress.compressTU_fn_compress_z, CTy.isVoid, CTy.unqual,
      Sem.castVal, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]

/-! ## 7. `compress` -/

private def CompressPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ (dest destLen source : Val) (sourceLen : BitVec 64),
    args = [dest, destLen, source, .int .u64 sourceLen] ∧
    Compress2Pre prog gEnv m0 os0 m os
      [dest, destLen, source, .int .u64 sourceLen, .int .i32 (BitVec.ofInt 32 (-1))]

private def CompressPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ (dest destLen source : Val) (sourceLen : BitVec 64),
    args = [dest, destLen, source, .int .u64 sourceLen] ∧
    Compress2Post prog gEnv m0 os0 m os
      [dest, destLen, source, .int .u64 sourceLen, .int .i32 (BitVec.ofInt 32 (-1))] ret m' os'

private theorem compress_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    let c2 := compress2FrozenSpec h hd
    let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
      SpecEnv.insert (fun _ => none) c2.spec
    vcFn prog Zlib.Spec.zlibPointerConfig specs Zlib.Compress.compressTU_fn_compress
      (AnnStmt.ofCStmt Zlib.Compress.compressTU_fn_compress.body)
      (CompressPre prog gEnv m0 os0) (CompressPost prog gEnv m0 os0) := by
  intro c2 specs m os args _ _ hpre
  rcases hpre with ⟨dest, destLen, source, sourceLen, rfl, hpre2⟩
  have ⟨_, _, dlb, dloff, _, _, _, _, hargs_eq, hdt, hst, _⟩ := hpre2
  cases hargs_eq
  dsimp only [Zlib.Compress.compressTU_fn_compress, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, AnnStmt.ofCStmtList, fnEntryState, fnEntryPost,
    List.zipWith, List.take, List.reverseAux, List.map, List.length]
  vc_unfold_to_loop
  have hlu : (prog.fnStatics "compress" ++ prog.globalEnv).lookup "compress2" = none :=
    baseEnv_lookup_none h h.prog_fnStatics_compress (by decide)
  have henum : Sem.enumConst? prog.tags "compress2" = none :=
    enumConst_prog_none h "compress2" (by decide)
  have hproto := h.prog_fnProtos_compress2
  have hspec : specs.toContracts "compress2" = some c2.spec.toCallContract := by
    simp [specs, SpecEnv.toContracts, c2.sym_eq, SpecEnv.insert, Zlib.Compress.compressTU_fn_compress2]
  dsimp only [vcVarCont, List.lookup]
  rw [hlu, henum, hproto]
  dsimp only [CTy.unqual]
  rw [hspec]
  refine ⟨c2.sym_eq, by rw [c2.retTy_eq]; rfl, by rw [c2.paramTys_eq]; rfl, c2.variadic_eq.symm, ?_⟩
  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
  vc_unfold_to_loop; vc_unfold_to_loop; vc_unfold_to_loop
  refine ⟨by rcases hdt with rfl | ⟨_, _, rfl⟩ <;> simp,
    by rcases hst with rfl | ⟨_, _, rfl⟩ <;> simp,
    by rintro ⟨⟩, by decide, ?_⟩
  have hco : Sem.coerceCallArgs m c2.spec.paramTys c2.spec.variadic
      [(dest, .ptr bytefCTy), (.ptr dlb dloff, .ptr uLongfCTy),
       (source, .ptr (.const_ bytefCTy)), (.int .u64 sourceLen, .int .u64),
       (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32)] =
      some [dest, .ptr dlb dloff, source, .int .u64 sourceLen, .int .i32 (BitVec.ofInt 32 (-1))] := by
    rw [c2.paramTys_eq, c2.variadic_eq]
    unfold Sem.coerceCallArgs
    rcases hdt with rfl | ⟨_, _, rfl⟩ <;> rcases hst with rfl | ⟨_, _, rfl⟩ <;>
      simp [Zlib.Compress.compressTU_fn_compress2, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  have hco_match : ∀ (P : List Val → Prop),
      P [dest, .ptr dlb dloff, source, .int .u64 sourceLen, .int .i32 (BitVec.ofInt 32 (-1))] →
      (match Sem.coerceCallArgs m c2.spec.paramTys c2.spec.variadic
          [(dest, .ptr bytefCTy), (.ptr dlb dloff, .ptr uLongfCTy),
           (source, .ptr (.const_ bytefCTy)), (.int .u64 sourceLen, .int .u64),
           (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32)] with | some coerced => P coerced | none => False) :=
    fun P hP => by rw [hco]; exact hP
  apply hco_match
  refine ⟨by rw [c2.pre_eq]; exact hpre2, fun rv m' os' hpost => ?_⟩
  rw [c2.post_eq] at hpost
  rcases hpost with ⟨hos, hlib', d', dl', s', sl', l', r, hargs', hret', heff'⟩
  subst hret'
  vc_unfold_to_loop
  exact ⟨dest, .ptr dlb dloff, source, sourceLen, rfl, hos, hlib', d', dl', s', sl', l', r, hargs',
    by simp [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt], heff'⟩

/-- Public API safety & bounded termination theorem for `compress`. -/
theorem compress_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Compress.compress_contract := by
  let c2 := compress2FrozenSpec h hd
  let cs : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Compress.compressTU_fn_compress
      (CompressPre prog gEnv m0 os0) (CompressPost prog gEnv m0 os0) :=
    FrozenCallSpec.of_vcFn_local
      (SpecEnv.insert (fun _ => none) c2.spec)
      Zlib.Compress.compressTU_fn_compress
      (AnnStmt.ofCStmt Zlib.Compress.compressTU_fn_compress.body)
      (CompressPre prog gEnv m0 os0) (CompressPost prog gEnv m0 os0)
      h.prog_fns_compress rfl
      (fun p hp => by
        simp only [Zlib.Compress.compressTU_fn_compress, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (Or.inl (by decide))
      (fun hle hblks ⟨dest, destLen, source, sourceLen, hargs, hos, hlib, d', dl', s', sl', l', r, hargs', hret, heff⟩ =>
        ⟨dest, destLen, source, sourceLen, hargs, hos, libGlobalsOk_of_blocks_eq hlib hblks,
          d', dl', s', sl', l', r, hargs', hret, heff.post_ext hle hblks⟩)
      (fun hslot ⟨dest, destLen, source, sourceLen, hargs, hpre2⟩ => by
        refine ⟨dest, destLen, source, sourceLen, hargs, ?_⟩
        rcases hpre2 with ⟨hlib, d', dlb, dloff, dlen, s', sl', l', hargs', hdt, hst, htc, hm0, herr, hrd, hsep_ds, hsrc, hdp⟩
        rcases htc with ⟨_, _, dlblk, hptr_dl, hb_dl, hp_dl, hin_dl, hal_dl⟩
        cases hptr_dl
        have hdl_not := hslot.not_mem_of_some hb_dl
        have htc' : TypedCell prog.tags _ (.ptr dlb dloff) (.int .u64) :=
          ⟨dlb, dloff, dlblk, rfl, hb_dl, hp_dl, hin_dl, hal_dl⟩
        refine ⟨hslot.libGlobalsOk hlib, d', dlb, dloff, dlen, s', sl', l', hargs', hdt, hst,
          hslot.typedCell htc', hm0, herr,
          by rw [readU64?_congr_block (hslot.agree dlb hdl_not)]; exact hrd, hsep_ds, ?_, ?_⟩
        · rcases hsrc with h0 | hnull | ⟨hr, hsep_sd⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl hnull)
          · exact Or.inr (Or.inr ⟨hslot.readable hr, hsep_sd⟩)
        · rcases hdp with rfl | ⟨hsep, hcond⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨hsep, ?_⟩
            by_cases hd0 : dlen = 0
            · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
              exact hslot.readable hcond
            · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
              simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
              exact ⟨hslot.writable hcond.1, hcond.2⟩)
      (fun hslot ⟨d1, dl1, s1, sl1, hargs1, hpre2⟩ ⟨d2, dl2, s2, sl2, hargs2, _, _, d', dl', s', sl', l', r, hargs', _, heff⟩ => by
        rw [hargs1] at hargs2
        cases hargs2
        rcases hpre2 with ⟨_, d3, dlb, dloff, dlen_c, s3, sl3, l3, hargs3, _, _, htc, _, _, hrd_c, _, _, hdp⟩
        rw [hargs3] at hargs'
        cases hargs'
        obtain ⟨_, _, _, hptr_dl, hb_c, _⟩ := htc
        cases hptr_dl
        have hdl_not := hslot.not_mem_of_some hb_c
        refine heff.post_stack (fun b hb => ⟨touchesBlock_nil b, ?_, id⟩)
        rintro (hdlb | ⟨dlen, hrd_m, hdpos, hdb⟩)
        · simp only [PtrBlock, Option.some.injEq] at hdlb; subst hdlb
          exact hdl_not hb
        · rw [readU64?_congr_block (hslot.agree dlb hdl_not), hrd_c, Option.some.injEq] at hrd_m
          subst hrd_m
          rcases hdp with rfl | ⟨_, hcond⟩
          · simp [PtrBlock] at hdb
          · have hne0 : (dlen_c == 0) = false := beq_false_of_ne (by omega)
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond
            rcases hcond.1 with ⟨db, doff, _, rfl, hdb_c, _⟩
            simp only [PtrBlock, Option.some.injEq] at hdb; subst hdb
            exact hslot.not_mem_of_some hdb_c hb)
      (fun hslot ⟨d1, dl1, s1, sl1, hargs1, hpre2⟩ ⟨d2, dl2, s2, sl2, hargs2, hos, hlib_a, d', dl', s', sl', l', r, hargs', hret, heff⟩ => by
        rw [hargs1] at hargs2
        cases hargs2
        rcases hpre2 with ⟨hlib_c, d3, dlb, dloff, dlen_c, s3, sl3, l3, hargs3, _, _, htc, _, _, hrd_c, _, _, _⟩
        rw [hargs3] at hargs'
        cases hargs'
        obtain ⟨_, _, _, hptr_dl, hb_c, _⟩ := htc
        cases hptr_dl
        have hdl_not := hslot.not_mem_of_some hb_c
        have heff_d := heff.post_drop hslot (fun _ _ hf => hf)
        refine ⟨d1, dl1, s1, sl1, hargs1, hos, hslot.drop_libGlobalsOk hlib_c hlib_a,
          d', .ptr dlb dloff, s', sl', l', r, hargs3, hret, ?_⟩
        refine heff_d.mono (fun _ _ h => h) (fun _ h => h) (fun b hb => ?_) (fun _ h => h)
        rcases hb with h1 | ⟨dlen, hrd_m, hdpos, hdb⟩
        · exact Or.inl h1
        · rw [readU64?_congr_block (hslot.agree dlb hdl_not)] at hrd_m
          exact Or.inr ⟨dlen, hrd_m, hdpos, hdb⟩)
      (compress_vcFn h hd)
  refine cs.spec.to_contractSafe_local h.prog_fns_compress rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_compress
    (by simp [Zlib.Compress.compressTU_fn_compress, Zlib.Compress.compress_contract])
    (fun p hp => by
      simp only [Zlib.Compress.compressTU_fn_compress, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    cs.sym_eq cs.variadic_eq cs.retTy_eq (by rw [cs.paramTys_eq]) ?_ ?_
  · intro v owned m os args hInv hpre hawt hargDisj _
    obtain ⟨dest, destLen, source, sLenVal, rfl, hdt, hdlt, hst, hslt⟩ := argsWellTyped_4 hawt
    simp only [ValHasCTy, CTy.unqual] at hdt hdlt hst hslt
    rcases hslt with ⟨sourceLen, rfl⟩
    dsimp only [Zlib.Compress.compress_contract] at hpre
    rcases hpre with ⟨⟨htc, _⟩, ⟨dlen1, hrd1, hsep_dd⟩, hsep_sd, ⟨dlen2, hrd2, hsep_ds⟩, hsrc_c, ⟨dlen, hrd, hdest_c⟩⟩
    have hsz_ul : sizeofTy prog.tags (.int .u64) = 8 := sizeofTy_u64_alias prog.tags (.int .u64) rfl
    rw [hsz_ul] at hsep_dd hsep_sd
    rw [hrd, Option.some.injEq] at hrd1 hrd2; subst hrd1 hrd2
    rcases htc with ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩
    have hdl_ne_err : dlb ≠ os0.errnoBlk := by
      have hdisj := hargDisj (.ptr dlb dloff) (by simp) dlb rfl
      rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
    have hdl_m0 : (m0.blocks dlb).isNone = true := by
      cases hm0 : m0.blocks dlb with
      | none => rfl
      | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdl_b hdl_p dlb (by simp [hm0]) hdl_ne_err rfl)
    rw [cs.pre_eq]
    refine ⟨dest, .ptr dlb dloff, source, sourceLen, rfl, hInv.toLibGlobalsOk,
      dest, dlb, dloff, dlen, source, sourceLen, BitVec.ofInt 32 (-1), rfl, hdt, hst,
      ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, hdl_in, hdl_al⟩, hdl_m0, hdl_ne_err, hrd, hsep_ds, ?_, ?_⟩
    · rcases hsrc_c with h0 | hnull | ⟨hr, _⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hnull)
      · exact Or.inr (Or.inr ⟨hr, hsep_sd⟩)
    · rcases hdest_c with rfl | ⟨_, hcond⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨hsep_dd, ?_⟩
        by_cases hd0 : dlen = 0
        · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hcond ⊢
          exact hcond
        · have hne0 : (dlen == 0) = false := beq_false_of_ne hd0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
          refine ⟨hcond, fun db doff hdp => ?_⟩
          subst hdp
          rcases hcond with ⟨_, _, dblk, hptr_d, hdb_b, hdb_p, _⟩
          cases hptr_d
          have hdb_ne_err : db ≠ os0.errnoBlk := by
            have hdisj := hargDisj (.ptr db doff) (by simp) db rfl
            rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
          have hdb_m0 : (m0.blocks db).isNone = true := by
            cases hm0 : m0.blocks db with
            | none => rfl
            | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdb_b hdb_p db (by simp [hm0]) hdb_ne_err rfl)
          exact ⟨hdb_m0, hdb_ne_err⟩
  · intro v owned m os args ret m' os' hInv hpre hawt hargDisj hmodStream hpost
    obtain ⟨dest, destLen, source, sLenVal, rfl, hdt, hdlt, hst, hslt⟩ := argsWellTyped_4 hawt
    simp only [ValHasCTy, CTy.unqual] at hdt hdlt hst hslt
    rcases hslt with ⟨sourceLen, rfl⟩
    dsimp only [Zlib.Compress.compress_contract] at hpre
    rcases hpre with ⟨⟨htc, hdl_own⟩, _, _, _, _, ⟨dlen0, hrd0, hdest_c⟩⟩
    rw [cs.post_eq] at hpost
    rcases hpost with ⟨d1, dl1, s1, sl1, hargs1, hos, _, d', dl', s', sl', l', r, hargs', hret, heff⟩
    subst hos; subst hret
    injection hargs1 with h1 hr1; subst h1
    injection hr1 with h2 hr2; subst h2
    injection hargs' with h1' hr1'; subst h1'
    injection hr1' with h2' hr2'; subst h2'
    let mb : BlockId → Prop := fun b => PtrBlock destLen = some b ∨
      (∃ dlen, readU64? m destLen = some dlen ∧ dlen > 0 ∧ PtrBlock dest = some b)
    have hmb_writes : ∀ b, mb b → Zlib.Spec.writes [dest, destLen] b := by
      intro b hmb
      rcases hmb with hdl | ⟨_, _, _, hd⟩
      · exact ⟨destLen, by simp, hdl⟩
      · exact ⟨dest, by simp, hd⟩
    have hmb_no_own : ∀ b, mb b → ¬ owned b := by
      intro b hmb
      rcases hmb with hdl | ⟨_, _, _, hd⟩
      · exact hdl_own b hdl
      · rcases hdest_c with rfl | ⟨hdest_own, _⟩
        · simp [PtrBlock] at hd
        · exact hdest_own b hd
    have hmb_rw : ∀ b, mb b → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw ∧
        (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
      intro b hmb
      rcases hmb with hdl | ⟨dlen, hrd, hdpos, hd⟩
      · rcases htc with ⟨dlb, dloff, dlblk, rfl, hdl_b, hdl_p, _⟩
        simp only [PtrBlock, Option.some.injEq] at hdl; subst hdl
        have hne_err : dlb ≠ os0.errnoBlk := by
          have hdisj := hargDisj (.ptr dlb dloff) (by simp) dlb rfl
          rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
        have hm0_n : (m0.blocks dlb).isNone = true := by
          cases hm0 : m0.blocks dlb with
          | none => rfl
          | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdl_b hdl_p dlb (by simp [hm0]) hne_err rfl)
        exact ⟨dlblk, hdl_b, hdl_p, hm0_n, hne_err⟩
      · rw [hrd0, Option.some.injEq] at hrd; subst hrd
        rcases hdest_c with rfl | ⟨_, hcond⟩
        · simp [PtrBlock] at hd
        · have hne0 : (dlen0 == 0) = false := beq_false_of_ne (by omega)
          simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcond
          rcases hcond with ⟨db, doff, dblk, rfl, hdb_b, hdb_p, _⟩
          simp only [PtrBlock, Option.some.injEq] at hd; subst hd
          have hne_err : db ≠ os0.errnoBlk := by
            have hdisj := hargDisj (.ptr db doff) (by simp) db rfl
            rw [← hInv.toBaseInv.errnoBlkEq]; exact fun heq => hdisj (Or.inl heq)
          have hm0_n : (m0.blocks db).isNone = true := by
            cases hm0 : m0.blocks db with
            | none => rfl
            | some _ => exact False.elim (hInv.m0_blocks_disjoint_of_writable hdb_b hdb_p db (by simp [hm0]) hne_err rfl)
          exact ⟨dblk, hdb_b, hdb_p, hm0_n, hne_err⟩
    have hno_stream : ∀ b k, (b, k) ∈ v.streams → ¬ Zlib.Spec.writes [dest, destLen] b := by
      intro b k hmem hw
      have hbad := hmodStream b k hmem hw
      simp [Zlib.Compress.compress_contract, Zlib.Compress.compressTU_fn_compress,
        CTy.unqual] at hbad
    have hInv' := compress_localEffect_to_ZlibInv hInv heff hmb_writes hmb_no_own hmb_rw hno_stream
    refine ⟨.int .i32 r, ?_, [], mb, (fun _ => False), (fun _ => False), owned, v,
      heff.to_osLocalEffect,
      fun b _ hm => by
        rcases hm with ht | hmb | hf
        · exact False.elim (touchesBlock_nil b ht)
        · exact Or.inr (Or.inr (Or.inl (hmb_writes b hmb)))
        · exact False.elim hf,
      fun _ hf => False.elim hf,
      fun _ h => Or.inl h,
      by dsimp [Zlib.Compress.compress_contract],
      hInv'⟩
    simp [Zlib.Compress.compressTU_fn_compress, CTy.isVoid, CTy.unqual,
      Sem.castVal, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]

end Zlib.Proof
