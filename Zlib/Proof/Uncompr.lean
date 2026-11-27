import Zlib.Proof.AutoHelpers

/-!
# Safety & Bounded-Termination Proofs for `uncompr.c` (`Zlib.Proof.Uncompr`)

Proves all 4 public API contracts of `Zlib/Uncompr.lean`:
- `uncompress2_z_safe` (`Zlib.Uncompr.uncompress2_z_contract`)
- `uncompress2_safe` (`Zlib.Uncompr.uncompress2_contract`)
- `uncompress_z_safe` (`Zlib.Uncompr.uncompress_z_contract`)
- `uncompress_safe` (`Zlib.Uncompr.uncompress_contract`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Uncompr

/-! ## Section 1 — Shared Helpers -/

private abbrev bytefPtrTy : CTy :=
  .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))

private abbrev constBytefPtrTy : CTy :=
  .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))

private abbrev zSizeTTy : CTy := .typedef "z_size_t" (.int .u64)
private abbrev zSizeTPtrTy : CTy := .ptr zSizeTTy
private abbrev uLongTTy : CTy := .typedef "uLong" (.int .u64)
private abbrev uLongfTTy : CTy := .typedef "uLongf" uLongTTy
private abbrev uLongPtrTy : CTy := .ptr uLongTTy
private abbrev uLongfPtrTy : CTy := .ptr uLongfTTy
private abbrev uIntConstTy : CTy := .const_ (.typedef "uInt" (.int .u32))
private abbrev zStreamTypedefTy : CTy := .typedef "z_stream" (.structTy "z_stream_s")

private theorem readVal_u64_tags_indep (tags : TypeEnv) {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (hty : ty.unqual = .int .u64) :
    Sem.readVal tags m b off ty = Sem.readVal [] m b off (.int .u64) := by
  unfold Sem.readVal
  rw [hty]
  rfl

private theorem readVal_u64_of_readU64? (tags : TypeEnv) {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {n : Nat} (hty : ty.unqual = .int .u64)
    (h : readU64? m (.ptr b off) = some n) :
    ∃ bv : BitVec IntKind.u64.bits, bv.toNat = n ∧ Sem.readVal tags m b off ty = some (.int .u64 bv) := by
  unfold readU64? at h
  dsimp only [bind, Option.bind] at h
  cases hr : Sem.readVal [] m b off (.int .u64) with
  | none => rw [hr] at h; cases h
  | some v =>
    rw [hr] at h
    cases v with
    | «int» k bv =>
      cases k <;> try (simp at h)
      exact ⟨bv, h, (readVal_u64_tags_indep tags hty).trans hr⟩
    | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => cases h

private theorem readU64?_of_readVal_u64 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {bv : BitVec IntKind.u64.bits} (hty : ty.unqual = .int .u64)
    (h : Sem.readVal tags m b off ty = some (.int .u64 bv)) :
    readU64? m (.ptr b off) = some bv.toNat := by
  have hr : Sem.readVal [] m b off (.int .u64) = some (.int .u64 bv) :=
    (readVal_u64_tags_indep tags hty).symm.trans h
  unfold readU64?
  simp [hr]

private theorem readU64?_congr_block {m1 m2 : Mem} {b : BlockId} {off : Int64}
    (heq : m2.blocks b = m1.blocks b) :
    readU64? m2 (.ptr b off) = readU64? m1 (.ptr b off) := by
  unfold readU64?
  dsimp only [bind, Option.bind]
  rw [readVal_eq_of_blocks_eq [] heq]

private theorem readU64?_some_isSome {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (h : readU64? m (.ptr b off) = some n) : (m.blocks b).isSome = true := by
  obtain ⟨bv, _, hr⟩ := readVal_u64_of_readU64? [] (ty := .int .u64) rfl h
  unfold Sem.readVal at hr
  cases hb : m.blocks b with
  | none => simp [hb, CTy.unqual] at hr
  | some _ => rfl

private theorem readU64?_stackSlotExt {m_clean m : Mem} {p : Val} {n : Nat} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : readU64? m_clean p = some n) :
    readU64? m p = some n := by
  cases p with
  | ptr b off =>
    have hs := readU64?_some_isSome h
    rw [readU64?_congr_block (hslot.agree b (hslot.not_mem_of_isSome hs))]
    exact h
  | undef | «void» | «int» _ _ | null | fnPtr _ | vaList _ => cases h

private theorem typedCell_u64_writeVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (hty : ty.unqual = .int .u64) (hnc : ty.isConst = false)
    (htc : TypedCell tags m (.ptr b off) (.int .u64)) (bv : BitVec IntKind.u64.bits) :
    ∃ m', Sem.writeVal m b off ty (.int .u64 bv) = some m' ∧
      MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 8) ∧
      TypedCell tags m' (.ptr b off) (.int .u64) ∧
      Sem.readVal tags m' b off ty = some (.int .u64 bv) ∧
      readU64? m' (.ptr b off) = some bv.toNat := by
  rcases htc with ⟨b', off', blk, hptr, hb, hperm, hin, hal⟩
  cases hptr
  have hin8 : Mem.inBounds blk off (sizeofTy tags ty) = true := by
    rw [← sizeofTy_unqual, hty]; exact hin
  have hal8 : Mem.isAligned blk off (alignofTy tags ty) = true := by
    rw [← alignofTy_unqual, hty]; exact hal
  have hvt : ValScalarTyped ty (.int .u64 bv) := by
    simp [ValScalarTyped, hty]
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some (tags := tags) hnc hb hperm hin8 hal8 hvt
  have hsz_ty : sizeofTy tags ty = 8 := by rw [← sizeofTy_unqual, hty, sizeofTy_int]; decide
  have hin_iff := inBounds_iff.mp hin
  have hoff_nat : off.toInt = (off.toInt.toNat : Int) := by omega
  have hmut : MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 8) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) hoff_nat (Nat.le_refl _)
      (by rw [hbs_len, hsz_ty]; exact Nat.le_refl _)
      (fun blk0 hb0 => by
        rw [hb, Option.some.injEq] at hb0; subst blk0
        exact ⟨_, writeBytes_blocks_eq hb hwb, ⟨BlockMetaEq.refl blk, fun _ => rfl⟩⟩)
  have hblk' := writeBytes_blocks_eq hb hwb
  have htc' : TypedCell tags m' (.ptr b off) (.int .u64) :=
    ⟨b, off, _, rfl, hblk', hperm, hin, hal⟩
  exact ⟨m', hwr, hmut, htc', hrd, readU64?_of_readVal_u64 hty hrd⟩

private theorem allocAt_fresh_libGlobals {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {bid : BlockId}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hle : m.nextBlock ≤ bid) :
    (m0.blocks bid).isNone = true ∧ bid ≠ os0.errnoBlk ∧
    ∀ {sz al : Nat} {perm : Perm} {kind : AllocKind} {base : UInt64} {init : Nat → MemByte}
      (hsz : sz < ptrDiffLimit) (hal : 0 < al) (hba : base.toNat % al = 0),
      LibGlobalsOk prog gEnv m0 os0 (allocAt m bid hle sz al perm kind base init hsz hal hba) os := by
  have hne_err : bid ≠ os0.errnoBlk := by
    intro heq; subst heq
    obtain ⟨eblk, heblk, _⟩ := hlib.2.2.errnoValid
    rw [hlib.2.2.errnoBlkEq] at heblk
    exact absurd (Nat.lt_of_lt_of_le (lt_nextBlock_of_some heblk) hle) (Nat.lt_irrefl _)
  have hm0_none : (m0.blocks bid).isNone = true := by
    cases hm0b : m0.blocks bid with
    | none => rfl
    | some blk0 =>
      exfalso
      have heq := hlib.2.2.roGlobals bid (by simp [hm0b]) hne_err
      rw [m.fresh bid hle, hm0b] at heq
      cases heq
  refine ⟨hm0_none, hne_err, fun hsz hal hba => ?_⟩
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hszE, halE, hpermE, hkindE⟩ := hbase.errnoValid
  have hne_err' : os.errnoBlk ≠ bid := by rw [hbase.errnoBlkEq]; exact hne_err.symm
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_, fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  · intro b hm0b hne0
    have hne_b : b ≠ bid := by
      intro heq; subst heq; cases hm0 : m0.blocks b <;> simp [hm0] at hm0b hm0_none
    rw [allocAt_blocks_ne (hne := hne_b)]
    exact hbase.roGlobals b hm0b hne0
  · exact ⟨eblk, by rw [allocAt_blocks_ne (hne := hne_err')]; exact heblk, hszE, halE, hpermE, hkindE⟩

private theorem memMutRange_libGlobalsOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hmut : MemMutRange m m' b lo hi)
    (hm0 : (m0.blocks b).isNone = true) (hne : b ≠ os0.errnoBlk) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hszE, halE, hpermE, hkindE⟩ := hbase.errnoValid
  have hne_err : os.errnoBlk ≠ b := by rw [hbase.errnoBlkEq]; exact hne.symm
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_, fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  · intro x hm0x hne0
    have hne_xb : x ≠ b := by
      intro heq; subst heq; cases hmx : m0.blocks x <;> simp [hmx] at hm0x hm0
    rw [hmut.2.1 x hne_xb]
    exact hbase.roGlobals x hm0x hne0
  · exact ⟨eblk, by rw [hmut.2.1 os.errnoBlk hne_err]; exact heblk, hszE, halE, hpermE, hkindE⟩

private theorem memMutRange_libGlobalsOk_of_rw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat} {blk : Block}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hmut : MemMutRange m m' b lo hi)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hszE, halE, hpermE, hkindE⟩ := hbase.errnoValid
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_, fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  · intro x hm0x hne0
    have hne_xb : x ≠ b := by
      intro heq; subst heq
      rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
      have hro := hnon x blk0 hblk0 hne0
      have heqm := hbase.roGlobals x hm0x hne0
      rw [hb, hblk0] at heqm; cases heqm
      rw [hrw] at hro; cases hro.1
    rw [hmut.2.1 x hne_xb]
    exact hbase.roGlobals x hm0x hne0
  · by_cases hbe : os.errnoBlk = b
    · subst hbe
      obtain ⟨eblk', he', hmeta, _⟩ := hmut.2.2 eblk heblk
      exact ⟨eblk', he', hmeta.1.trans hszE, hmeta.2.1.trans halE,
        hmeta.2.2.1.trans hpermE, hmeta.2.2.2.1.trans hkindE⟩
    · exact ⟨eblk, by rw [hmut.2.1 os.errnoBlk hbe]; exact heblk, hszE, halE, hpermE, hkindE⟩

private theorem roExt_libGlobalsOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hro : ROExt m m') :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hszE, halE, hpermE, hkindE⟩ := hbase.errnoValid
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_, fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  · intro b hm0b hne0
    have heq := hbase.roGlobals b hm0b hne0
    rcases Option.isSome_iff_exists.mp hm0b with ⟨blk0, hblk0⟩
    have hmb : m.blocks b = some blk0 := heq.trans hblk0
    exact (hro.2.1 b (lt_nextBlock_of_some hmb)).trans heq
  · exact ⟨eblk, (hro.2.1 os.errnoBlk (lt_nextBlock_of_some heblk)).trans heblk,
      hszE, halE, hpermE, hkindE⟩

private theorem libGlobalsOk_of_blocks_eq {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m2 : Mem} {os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m1 os) (hblks : ∀ b, m2.blocks b = m1.blocks b) :
    LibGlobalsOk prog gEnv m0 os0 m2 os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hszE, halE, hpermE, hkindE⟩ := hbase.errnoValid
  refine ⟨hall, hnon, fun b hm0b hne0 => (hblks b).trans (hbase.roGlobals b hm0b hne0),
    hbase.errnoBlkEq, ⟨eblk, (hblks os.errnoBlk).trans heblk, hszE, halE, hpermE, hkindE⟩,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩

private theorem stream_ne_errnoBlk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    {sb : BlockId} {sw : StreamWit}
    (hsw : StreamStateInv prog.tags gEnv m sb sw.kind sw) :
    sb ≠ os.errnoBlk := by
  intro heq
  subst heq
  obtain ⟨eblk, heblk, hsz4, _, _, _⟩ := hinv.toBaseInv.errnoValid
  have hst := hsw.state_eq
  unfold readField? at hst
  have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" =
      some (56, .ptr (.structTy "internal_state")) :=
    h.base.prog_tags_eq ▸ fieldLayout_z_stream_s_state
  rw [hfl] at hst
  dsimp only [bind, Option.bind] at hst
  unfold Sem.readVal at hst
  simp only [CTy.unqual, heblk, bind, Option.bind, guard] at hst
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = 56 := by decide
  rw [h56] at hst
  cases hal : Mem.isAligned eblk 56 8 with
  | false => simp [hal] at hst
  | true =>
    rw [hal] at hst
    simp only [↓reduceIte, pure, Pure.pure] at hst
    have hnb : Mem.inBounds eblk 56 8 = false := by
      unfold Mem.inBounds
      rw [hsz4]
      decide
    have hrb : m.readBytes os.errnoBlk 56 8 = none := by
      unfold Mem.readBytes
      rw [heblk]
      dsimp only [bind, Option.bind]
      rw [hnb]
      rfl
    rw [hrb] at hst
    cases hst

/-- Preserve `ZlibInv` verbatim (`v' = v, owned' = owned`) across a pure `LocalEffect` that only
mutates `.rw` blocks outside `owned` and outside active `v.streams`. -/
private theorem localEffect_preserve_zlibInv_same
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mb : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : LocalEffect m m' os os' [] mb (fun _ => False) (fun _ => False))
    (hmb_rw : ∀ b, mb b → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw)
    (hmb_not_owned : ∀ b, mb b → ¬ owned b)
    (hmb_not_stream : ∀ b k, (b, k) ∈ v.streams → ¬ mb b) :
    ZlibInv prog gEnv m0 os0 v owned m' os' := by
  have hinv_copy := hinv
  rcases hinv with ⟨hbase, hall, hnon, hze, streamWits, gzWits,
    hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have heff_os := heff.to_osLocalEffect
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    refine hinv_copy.roGlobals_preserved_of_osLocalEffect heff_os fun b blk hb _ hp => ?_
    refine ⟨touchesBlock_nil b, fun hmb => ?_, id, fun _ => heff.2.1 ▸ rfl⟩
    obtain ⟨blk2, hb2, hrw⟩ := hmb_rw b hmb
    rw [hb] at hb2; cases hb2; rw [hp] at hrw; cases hrw
  have hsw_old : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ ¬ (p.1 ∈ p.2.ownedList) := by
    intro p hp
    refine ⟨(hst p hp).1, fun hmem => (hst p hp).2 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hmem))⟩
  have ⟨hsw', hgz'⟩ := LocalEffect_to_ZlibInv_untouched_others (owned' := owned)
    heff_os hsw_old hgz hroG
    (fun _ => True) (fun _ => True)
    (fun p hp _ => by
      have hmem_v : (p.1, p.2.kind) ∈ v.streams := by
        rw [← hms]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      refine ⟨⟨touchesBlock_nil _, hmb_not_stream p.1 p.2.kind hmem_v, id,
        stream_ne_errnoBlk h hinv_copy (hst p hp).1, fun _ => heff.2.1 ▸ rfl⟩,
        fun b hb => ?_, fun _ _ => ⟨id, fun _ => heff.2.1 ▸ rfl⟩, (hst p hp).2⟩
      have hown_b : owned b := (hown b).mpr (mem_allOwnedList_of_stream hp hb)
      have hne_err : b ≠ os.errnoBlk := by
        intro heq; subst b
        obtain ⟨blk, hbm, hk, _⟩ := (hst p hp).1.owned_heap os.errnoBlk hb
        obtain ⟨eblk, heblk, _, _, _, hge⟩ := hbase.errnoValid
        rw [hbm] at heblk; cases heblk; rw [hk] at hge; cases hge
      exact ⟨touchesBlock_nil _, fun hmb => hmb_not_owned b hmb hown_b, id, hne_err,
        fun _ => heff.2.1 ▸ rfl⟩)
    (fun gw hgw _ b hb => by
      have hown_b : owned b := (hown b).mpr (mem_allOwnedList_of_gz hgw hb)
      have hne_err : b ≠ os.errnoBlk := by
        intro heq; subst b
        obtain ⟨blk, hbm, hk, _⟩ := (hgz gw hgw).owned_heap os.errnoBlk hb
        obtain ⟨eblk, heblk, _, _, _, hge⟩ := hbase.errnoValid
        rw [hbm] at heblk; cases heblk; rw [hk] at hge; cases hge
      exact ⟨touchesBlock_nil _, fun hmb => hmb_not_owned b hmb hown_b, id, hne_err,
        fun _ => heff.2.1 ▸ rfl⟩)
  refine LocalEffect_to_ZlibInv hinv_copy heff ?_ streamWits gzWits
    hms hmg hnd_v hnd_all hown (fun p hp => hsw' p hp trivial) (fun gw hgw => hgz' gw hgw trivial)
  intro b hm0b hne0
  refine ⟨touchesBlock_nil _, fun hmb => ?_, id⟩
  obtain ⟨blk, hb, hrw⟩ := hmb_rw b hmb
  exact hinv_copy.m0_blocks_disjoint_of_writable hb hrw b hm0b hne0 rfl

/-- Drop fresh stack blocks `bs` via `Mem.freeStack` from a `LocalEffect` with no heap alloc/free. -/
private theorem localEffect_freeStack {m_clean m1 m_after : Mem} {os os' : OSState}
    {mb mb' : BlockId → Prop} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m1)
    (heff : LocalEffect m1 m_after os os' [] mb (fun _ => False) (fun _ => False))
    (hstk_after : ∀ b ∈ bs, ∃ blk, m_after.blocks b = some blk ∧ blk.kind = .stack)
    (hmb_imp : ∀ b, (m_clean.blocks b).isSome = true → mb b → mb' b) :
    LocalEffect m_clean (m_after.freeStack bs) os os' [] mb' (fun _ => False) (fun _ => False) := by
  have hdrop_eq : ∀ b, (m_after.freeStack bs).blocks b = (dropBlks m_after bs).blocks b := by
    intro b
    by_cases hm : b ∈ bs
    · obtain ⟨blk, hb, hk⟩ := hstk_after b hm
      rw [freeStack_blocks_mem_stack m_after bs hm hb hk, dropBlks_blocks_mem m_after bs hm]
    · rw [freeStack_blocks_not_mem m_after bs hm, dropBlks_blocks_not_mem m_after bs hm]
  have hdropped := LocalEffect.post_drop hslot heff (fun _ _ hf => hf)
  have hfs := LocalEffect.post_ext (m2 := m_after.freeStack bs)
    (by rw [freeStack_nextBlock, dropBlks_nextBlock]; exact Nat.le_refl _) hdrop_eq hdropped
  rcases hfs with ⟨hnext, hos, hp, hm, hfr, hal⟩
  refine ⟨hnext, hos, ?_, ?_, hfr, hal⟩
  · intro b hs hnt hnm hnf
    exact hp b hs hnt (fun hmb => hnm (hmb_imp b hs hmb)) hnf
  · intro b blk hb htm hnf
    by_cases hmb : mb b
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb (Or.inr hmb) hnf
      exact ⟨blk', hb', hmeta, fun hnm => False.elim (hnm (hmb_imp b (by simp [hb]) hmb))⟩
    · have heq := hp b (by simp [hb]) (touchesBlock_nil b) hmb hnf
      exact ⟨blk, heq.trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩

/-- `StackSlotExt` for a single `allocAt` stack allocation. -/
private theorem stackSlotExt_allocAt {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {sz al : Nat} {base : UInt64} {init : Nat → MemByte}
    (hsz : sz < ptrDiffLimit) (hal : 0 < al) (hba : base.toNat % al = 0) :
    StackSlotExt [bid] m (allocAt m bid hle sz al .rw .stack base init hsz hal hba) where
  next_le := Nat.le_trans hle (Nat.le_succ _)
  abs_clean := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b; exact m.fresh bid hle
  agree := fun b hb => by
    simp only [List.mem_singleton] at hb
    exact allocAt_blocks_ne m bid hle sz al .rw .stack base init hsz hal hba hb
  lt_next := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b; exact Nat.lt_succ_self bid
  is_stack := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b
    exact ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩

/-- `readBytes` preservation on a byte range disjoint from a `MemMutRange`. -/
private theorem readBytes_of_memMutRange_disj {m m' : Mem} {b : BlockId} {lo hi : Nat}
    {off : Int64} {len : Nat}
    (hmut : MemMutRange m m' b lo hi) (hb_some : (m.blocks b).isSome = true)
    (hdisj : off.toInt.toNat + len ≤ lo ∨ hi ≤ off.toInt.toNat) :
    m'.readBytes b off len = m.readBytes b off len := by
  rcases Option.isSome_iff_exists.mp hb_some with ⟨blk, hb⟩
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hb
  unfold Mem.readBytes
  rw [hb, hb']
  dsimp only [bind, Option.bind]
  have hin_eq : Mem.inBounds blk' off len = Mem.inBounds blk off len := by
    unfold Mem.inBounds; rw [hmeta.1]
  rw [hin_eq]
  cases hin : Mem.inBounds blk off len with
  | false => rfl
  | true =>
    simp only [guard, ↓reduceIte, pure, Pure.pure, Option.some.injEq]
    apply List.map_congr_left
    intro i hi_mem
    have hi_lt : i < len := List.mem_range.mp hi_mem
    exact hbytes (off.toInt.toNat + i) (by omega)

private theorem readVal_of_memMutRange_disj (tags : TypeEnv) {m m' : Mem} {b : BlockId}
    {lo hi : Nat} {off : Int64} {ty : CTy}
    (hmut : MemMutRange m m' b lo hi) (hb_some : (m.blocks b).isSome = true)
    (hdisj : off.toInt.toNat + sizeofTy tags ty ≤ lo ∨ hi ≤ off.toInt.toNat) :
    Sem.readVal tags m' b off ty = Sem.readVal tags m b off ty := by
  rcases Option.isSome_iff_exists.mp hb_some with ⟨blk, hb⟩
  obtain ⟨blk', hb', hmeta, _⟩ := hmut.2.2 blk hb
  have hal_eq : ∀ al, Mem.isAligned blk' off al = Mem.isAligned blk off al := fun al => by
    unfold Mem.isAligned; rw [hmeta.2.2.2.2]
  have hsz_unq : sizeofTy tags ty.unqual = sizeofTy tags ty := sizeofTy_unqual tags ty
  unfold Sem.readVal
  rw [hb, hb']
  cases hu : ty.unqual with
  | «int» k =>
    simp only [CTy.intKind?, CTy.unqual, hal_eq, bind, Option.bind]
    have hsz_k : k.bytes = sizeofTy tags ty := by
      rw [← hsz_unq, hu, sizeofTy_int]
    rw [readBytes_of_memMutRange_disj hmut hb_some (by rw [hsz_k]; exact hdisj)]
  | enumTy _ isU =>
    simp only [CTy.intKind?, CTy.unqual, hal_eq, bind, Option.bind]
    have hsz_e : (if isU then IntKind.u32 else IntKind.i32).bytes = sizeofTy tags ty := by
      rw [← hsz_unq, hu]; cases isU <;> simp [sizeofTy, IntKind.bytes, IntKind.bits]
    rw [readBytes_of_memMutRange_disj hmut hb_some (by rw [hsz_e]; exact hdisj)]
  | ptr _ =>
    simp only [hal_eq, bind, Option.bind]
    have hsz_p : 8 = sizeofTy tags ty := by rw [← hsz_unq, hu, sizeofTy_ptr]
    rw [readBytes_of_memMutRange_disj hmut hb_some (by rw [hsz_p]; exact hdisj)]
  | fnPtr _ _ _ =>
    simp only [hal_eq, bind, Option.bind]
    have hsz_f : 8 = sizeofTy tags ty := by rw [← hsz_unq, hu]; simp [sizeofTy]
    rw [readBytes_of_memMutRange_disj hmut hb_some (by rw [hsz_f]; exact hdisj)]
  | vaList =>
    simp only [bind, Option.bind]
    rw [readBytes_of_memMutRange_disj hmut hb_some (by rw [← hu, hsz_unq]; exact hdisj)]
  | «void» | array _ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _
  | const_ _ | typedef _ _ => rfl

private theorem readField?_zStream_of_memMutRange_disj {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {sb : BlockId} {lo hi : Nat}
    {fld : String} {fd : FieldDesc}
    (hmut : MemMutRange m m' sb lo hi) (hb_some : (m.blocks sb).isSome = true)
    (hf : zStreamSchema.field? fld = some fd)
    (hdisj : fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) :
    readField? prog.tags m' (.ptr sb 0) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb 0) "z_stream_s" fld := by
  have hok := zStreamLayoutOK_of_init h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl := hok.fieldLayoutSome fd hmem
  have hsz := (hok.fieldSizesAligns fd hmem).1
  unfold readField?
  dsimp only [bind, Option.bind]
  simp only [zStreamSchema] at hfl
  rw [← hname, hfl]
  dsimp only
  have h0_eq : (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt = fd.off := by
    have hlt : (fd.off : Int) < 2 ^ 63 := by
      have hle := (hok.fieldMeta hmem).2.1
      simp only [zStreamSchema] at hle
      omega
    simpa using int64_ofInt_toInt (by omega) hlt
  exact readVal_of_memMutRange_disj prog.tags hmut hb_some
    (by rw [h0_eq, Int.toNat_natCast, hsz]; exact hdisj)

private theorem readNatField?_zStream_of_memMutRange_disj {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {sb : BlockId} {lo hi : Nat}
    {fld : String} {fd : FieldDesc}
    (hmut : MemMutRange m m' sb lo hi) (hb_some : (m.blocks sb).isSome = true)
    (hf : zStreamSchema.field? fld = some fd)
    (hdisj : fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) :
    readNatField? prog.tags m' (.ptr sb 0) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb 0) "z_stream_s" fld := by
  unfold readNatField?
  rw [readField?_zStream_of_memMutRange_disj h hmut hb_some hf hdisj]

/-- Writing any field in bytes `[lo, hi)` with `hi ≤ 56` on `z_stream_s` preserves `InflateStateInv`. -/
private theorem inflateStateInv_of_zStream_low_write {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {sb : BlockId} {lo hi : Nat}
    {iw : InflateWitness}
    (hmut : MemMutRange m m' sb lo hi) (hb_some : (m.blocks sb).isSome = true)
    (hhi : hi ≤ 56) (hdisj_sb : sb ∉ iw.ownedList)
    (hsb_stack : ∃ blk, m.blocks sb = some blk ∧ blk.kind = .stack)
    (hinv : InflateStateInv prog.tags gEnv m (.ptr sb 0) iw) :
    InflateStateInv prog.tags gEnv m' (.ptr sb 0) iw := by
  refine InflateStateInv.congr_blocks rfl ?_ ?_ ?_ hinv
  · intro b hb
    exact hmut.2.1 b (fun heq => hdisj_sb (heq ▸ hb))
  · refine ⟨
      readField?_zStream_of_memMutRange_disj h hmut hb_some (fld := "state") rfl (Or.inr (by dsimp only; omega)),
      readField?_zStream_of_memMutRange_disj h hmut hb_some (fld := "zalloc") rfl (Or.inr (by dsimp only; omega)),
      readField?_zStream_of_memMutRange_disj h hmut hb_some (fld := "zfree") rfl (Or.inr (by dsimp only; omega)),
      readField?_zStream_of_memMutRange_disj h hmut hb_some (fld := "opaque") rfl (Or.inr (by dsimp only; omega))⟩
  · intro b blk hb hk _
    have hne : b ≠ sb := by
      intro heq; subst heq
      obtain ⟨sblk, hsblk, hsk⟩ := hsb_stack
      rw [hb] at hsblk; cases hsblk; rw [hk] at hsk; cases hsk
    exact hmut.2.1 b hne

private theorem readVal_u32_of_readNatField?_zStream {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {sb : BlockId}
    {fld : String} {fd : FieldDesc} {n : Nat}
    (hf : zStreamSchema.field? fld = some fd) (hty : fd.ty.unqual = .int .u32)
    (hr : readNatField? prog.tags m (.ptr sb 0) "z_stream_s" fld = some n) :
    ∃ u : BitVec IntKind.u32.bits, u.toNat = n ∧
      Sem.readVal prog.tags m sb (Int64.ofInt ((0 : Int64).toInt + fd.off)) fd.ty = some (.int .u32 u) := by
  have hok := zStreamLayoutOK_of_init h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl := hok.fieldLayoutSome fd hmem
  simp only [zStreamSchema] at hfl
  unfold readNatField? readField? at hr
  dsimp only [bind, Option.bind] at hr
  rw [← hname, hfl] at hr
  dsimp only at hr
  cases hrv : Sem.readVal prog.tags m sb (Int64.ofInt ((0 : Int64).toInt + fd.off)) fd.ty with
  | none => rw [hrv] at hr; cases hr
  | some v =>
    rw [hrv] at hr
    have hk_eq : ∃ u : BitVec IntKind.u32.bits, v = .int .u32 u := by
      have hrv' := hrv
      unfold Sem.readVal at hrv'
      rw [hty] at hrv'
      simp only [CTy.intKind?, CTy.unqual, bind, Option.bind] at hrv'
      cases hb : m.blocks sb with
      | none => simp [hb] at hrv'
      | some blk =>
        simp only [hb, guard, failure, Alternative.failure] at hrv'
        cases hal : Mem.isAligned blk (Int64.ofInt ((0 : Int64).toInt + fd.off)) IntKind.u32.align with
        | false =>
          rw [hal] at hrv'; simp at hrv'
        | true =>
          rw [hal] at hrv'; simp only [↓reduceIte] at hrv'
          cases hrb : m.readBytes sb (Int64.ofInt ((0 : Int64).toInt + fd.off)) IntKind.u32.bytes with
          | none => rw [hrb] at hrv'; cases hrv'
          | some bs =>
            rw [hrb] at hrv'
            simp only [pure, Pure.pure] at hrv'
            cases hd : Mem.decodeInt .u32 bs with
            | none => rw [hd] at hrv'; cases hrv'
            | some u => rw [hd] at hrv'; exact ⟨u, (Option.some.inj hrv').symm⟩
    obtain ⟨u, rfl⟩ := hk_eq
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
    exact ⟨u, hr, rfl⟩

private theorem structAt_zStream_with_avails {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {sb : BlockId}
    {availInBv availOutBv : BitVec IntKind.u32.bits}
    (htc : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hai : Sem.readVal prog.tags m sb (Int64.ofInt ((0 : Int64).toInt + 8)) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 availInBv))
    (hao : Sem.readVal prog.tags m sb (Int64.ofInt ((0 : Int64).toInt + 32)) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 availOutBv)) :
    StructAt prog.tags m sb 0 zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 availInBv)).set "avail_out" (.int .u32 availOutBv)) := by
  have hs0 := TypedCell.to_structAt_empty (zStreamLayoutOK_of_init h) htc
  refine ⟨hs0.layoutOK, hs0.cell, fun f v hf hv => ?_⟩
  simp only [FieldVals.set, FieldVals.empty] at hv
  by_cases h1 : f.name = "avail_out"
  · simp only [h1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
    subst hv
    have hfd : zStreamSchema.field? "avail_out" = some f := by
      rw [← h1]; exact hs0.layoutOK.field?_of_mem hf
    have hfeq : f = ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩ :=
      Option.some.inj (hfd.symm.trans (by rfl))
    rw [hfeq]; exact hao
  · have hb1 : (f.name == "avail_out") = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases h2 : f.name = "avail_in"
    · simp only [h2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      have hfd : zStreamSchema.field? "avail_in" = some f := by
        rw [← h2]; exact hs0.layoutOK.field?_of_mem hf
      have hfeq : f = ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩ :=
        Option.some.inj (hfd.symm.trans (by rfl))
      rw [hfeq]; exact hai
    · have hb2 : (f.name == "avail_in") = false := beq_false_of_ne h2
      simp [hb2] at hv

private theorem readable_mono_len {m : Mem} {p : Val} {n1 n2 : Nat}
    (h : Readable m p n2) (hle : n1 ≤ n2) : Readable m p n1 := by
  rcases h with ⟨b, off, blk, rfl, hb, hin, hbytes⟩
  have hin_iff := inBounds_iff.mp hin
  exact ⟨b, off, blk, rfl, hb, inBounds_iff.mpr ⟨hin_iff.1, by omega⟩,
    fun i hi => hbytes i (Nat.lt_of_lt_of_le hi hle)⟩

private theorem writable_mono_len {m : Mem} {p : Val} {n1 n2 : Nat}
    (h : Writable m p n2) (hle : n1 ≤ n2) : Writable m p n1 := by
  rcases h with ⟨b, off, blk, rfl, hb, hp, hin⟩
  have hin_iff := inBounds_iff.mp hin
  exact ⟨b, off, blk, rfl, hb, hp, inBounds_iff.mpr ⟨hin_iff.1, by omega⟩⟩

private theorem writable_zero_to_readable {m : Mem} {p : Val}
    (h : Writable m p 0) : Readable m p 0 := by
  rcases h with ⟨b, off, blk, rfl, hb, _, hin⟩
  exact ⟨b, off, blk, rfl, hb, hin, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

private theorem readable_advance {m : Mem} {b : BlockId} {off : Int64} {n d : Nat}
    (h : Readable m (.ptr b off) n) (hd : d ≤ n) :
    Readable m (.ptr b (Int64.ofInt (off.toInt + d))) (n - d) := by
  rcases h with ⟨b', off', blk, hptr, hb, hin, hbytes⟩
  cases hptr
  have hin_iff := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hoff_new : (Int64.ofInt (off.toInt + d)).toInt = off.toInt + d :=
    int64_ofInt_toInt (by omega) (by omega)
  refine ⟨b, Int64.ofInt (off.toInt + d), blk, rfl, hb,
    inBounds_iff.mpr ⟨by omega, by omega⟩, fun i hi => ?_⟩
  have heq : (Int64.ofInt (off.toInt + d)).toInt.toNat + i = off.toInt.toNat + (d + i) := by omega
  rw [heq]
  exact hbytes (d + i) (by omega)

private theorem writable_advance {m m' : Mem} {b : BlockId} {off : Int64} {n d : Nat}
    (h : Writable m (.ptr b off) n) (hd : d ≤ n)
    (hmeta : ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    Writable m' (.ptr b (Int64.ofInt (off.toInt + d))) (n - d) := by
  rcases h with ⟨b', off', blk, hptr, hb, hp, hin⟩
  cases hptr
  obtain ⟨blk', hb', hm⟩ := hmeta blk hb
  have hin_iff := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hoff_new : (Int64.ofInt (off.toInt + d)).toInt = off.toInt + d :=
    int64_ofInt_toInt (by omega) (by omega)
  exact ⟨b, Int64.ofInt (off.toInt + d), blk', rfl, hb', hm.2.2.1.trans hp,
    inBounds_iff.mpr ⟨by omega, by rw [hm.1]; omega⟩⟩

private theorem readable_of_blocks_eq {m1 m2 : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (h : Readable m1 (.ptr b off) n) (heq : m2.blocks b = m1.blocks b) :
    Readable m2 (.ptr b off) n := by
  rcases h with ⟨_, _, blk, hptr, hb, hin, hbytes⟩
  cases hptr
  exact ⟨b, off, blk, rfl, heq.trans hb, hin, hbytes⟩

private theorem writable_of_blockMetaEq {m1 m2 : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (h : Writable m1 (.ptr b off) n)
    (hmeta : ∀ blk, m1.blocks b = some blk → ∃ blk', m2.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    Writable m2 (.ptr b off) n := by
  rcases h with ⟨_, _, blk, hptr, hb, hp, hin⟩
  cases hptr
  obtain ⟨blk', hb', hm⟩ := hmeta blk hb
  have hin' : Mem.inBounds blk' off n = true := by unfold Mem.inBounds at hin ⊢; rw [hm.1]; exact hin
  exact ⟨b, off, blk', rfl, hb', hm.2.2.1.trans hp, hin'⟩

private theorem structAt_to_typedCell_zStream {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {vals : FieldVals} (hs : StructAt tags m b off zStreamSchema true vals) :
    TypedCell tags m (.ptr b off) (.structTy "z_stream_s") := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  refine ⟨b, off, blk, rfl, hb, hrw rfl, ?_, ?_⟩
  · have hsz : sizeofTy tags (.structTy "z_stream_s") = zStreamSchema.size := hs.layoutOK.sizeEq
    rw [hsz]; exact hin
  · have hal_eq : alignofTy tags (.structTy "z_stream_s") = zStreamSchema.align := hs.layoutOK.alignEq
    rw [hal_eq]; exact hal

private theorem zlibVersion_strLit_optCString {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} (hsz : "1.4.0.1-motley".utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m bid hle ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧ OptCString m' (.ptr bid 0) := by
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
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs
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
  exact ⟨hro, Or.inr ⟨bid, 0, "1.4.0.1-motley".utf8ByteSize, rfl, hstr⟩⟩

/-! ## Section 2 — `uncompress2_z` -/

private def Uncompress2ZMut (m : Mem) (dest destLen sourceLen : Val) (b : BlockId) : Prop :=
  (∃ d0, readU64? m destLen = some d0 ∧ d0 > 0 ∧ PtrBlock dest = some b) ∨
  PtrBlock destLen = some b ∨ PtrBlock sourceLen = some b

private def Uncompress2ZPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ dest destLen source sourceLen,
    args = [dest, destLen, source, sourceLen] ∧
    (dest = .null ∨ ∃ db doff, dest = .ptr db doff) ∧
    (source = .null ∨ ∃ sb soff, source = .ptr sb soff) ∧
    OptTypedCell prog.tags m sourceLen (.int .u64) ∧
    OptTypedCell prog.tags m destLen (.int .u64) ∧
    PtrDisjoint dest destLen ∧ PtrDisjoint dest source ∧ PtrDisjoint dest sourceLen ∧
    PtrDisjoint destLen source ∧ PtrDisjoint destLen sourceLen ∧ PtrDisjoint source sourceLen ∧
    (sourceLen = .null ∨ ∃ len0, readU64? m sourceLen = some len0 ∧
      (len0 = 0 ∨ source = .null ∨ Readable m source len0)) ∧
    (destLen = .null ∨ ∃ left0, readU64? m destLen = some left0 ∧
      (left0 = 0 ∨ dest = .null ∨ Writable m dest left0))

private def Uncompress2ZPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (dest destLen source sourceLen : Val) (rv : BitVec IntKind.i32.bits),
    args = [dest, destLen, source, sourceLen] ∧
    ret = .int .i32 rv ∧
    LocalEffect m m' os os' [] (Uncompress2ZMut m dest destLen sourceLen)
      (fun _ => False) (fun _ => False) ∧
    (sourceLen = .null ∨ ∃ v, readU64? m' sourceLen = some v) ∧
    (destLen = .null ∨ ∃ v, readU64? m' destLen = some v)

private noncomputable def uncompress2ZSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
  SpecEnv.insert
    (SpecEnv.insert
      (SpecEnv.insert
        (SpecEnv.empty prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt))
        hi.inflateInit_.spec)
      hi.inflate.spec)
    hi.inflateEnd.spec

private def uncompress2ZMeas (tags : TypeEnv) (s : SymState) : Nat :=
  let lenNat := match s.regs.lookup "len" with
    | some (.int .u64 bv, _) => bv.toNat
    | _ => 0
  let leftNat := match s.regs.lookup "left" with
    | some (.int .u64 bv, _) => bv.toNat
    | _ => 0
  let (availIn, availOut) := match s.stack.lookup "stream" with
    | some (sb, _) =>
      ((readNatField? tags s.mem (.ptr sb 0) "z_stream_s" "avail_in").getD 0,
       (readNatField? tags s.mem (.ptr sb 0) "z_stream_s" "avail_out").getD 0)
    | _ => (0, 0)
  lenNat + availIn + leftNat + availOut

private def uncompress2ZLoopInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (streamBid : BlockId) (iw0 iw : InflateWitness)
    (dest1 source destLen sourceLen : Val)
    (len0Bv left0Bv lenBv leftBv : BitVec IntKind.u64.bits)
    (errBv : BitVec IntKind.i32.bits)
    (nextIn nextOut : Val) (availInBv availOutBv : BitVec IntKind.u32.bits),
    s0.stack = [("stream", streamBid, zStreamTypedefTy)] ∧
    s.stack = [("stream", streamBid, zStreamTypedefTy)] ∧
    s0.regs =
      [("left", .int .u64 left0Bv, zSizeTTy),
       ("len", .int .u64 len0Bv, zSizeTTy),
       ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
       ("err", .int .i32 0, .int .i32),
       ("sourceLen", sourceLen, zSizeTPtrTy),
       ("source", source, constBytefPtrTy),
       ("destLen", destLen, zSizeTPtrTy),
       ("dest", dest1, bytefPtrTy)] ∧
    s.regs =
      [("left", .int .u64 leftBv, zSizeTTy),
       ("len", .int .u64 lenBv, zSizeTTy),
       ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
       ("err", .int .i32 errBv, .int .i32),
       ("sourceLen", sourceLen, zSizeTPtrTy),
       ("source", source, constBytefPtrTy),
       ("destLen", destLen, zSizeTPtrTy),
       ("dest", dest1, bytefPtrTy)] ∧
    s.os = s0.os ∧
    n = lenBv.toNat + availInBv.toNat + leftBv.toNat + availOutBv.toNat ∧
    LibGlobalsOk prog gEnv m0 os0 s.mem s.os ∧
    (∃ sblk, s.mem.blocks streamBid = some sblk ∧ sblk.kind = .stack) ∧
    StructAt prog.tags s.mem streamBid 0 zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 availInBv)).set "avail_out" (.int .u32 availOutBv)) ∧
    (m0.blocks streamBid).isNone = true ∧ streamBid ≠ os0.errnoBlk ∧
    InflateStateInv prog.tags gEnv s0.mem (.ptr streamBid 0) iw0 ∧
    iw0.win? = none ∧
    streamBid ∉ iw0.ownedList ∧
    HeapBlocksFreshFromLib m0 os0 iw0.ownedList ∧
    InflateStateInv prog.tags gEnv s.mem (.ptr streamBid 0) iw ∧
    iw.stBid = iw0.stBid ∧
    (iw.win? = none ∨
      ∃ wb, iw.win? = some wb ∧ (s0.mem.blocks wb).isNone = true ∧ wb ≠ streamBid ∧
        (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ≠ iw0.stBid) ∧
    (∃ ti, readNatField? prog.tags s.mem (.ptr streamBid 0) "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? prog.tags s.mem (.ptr streamBid 0) "z_stream_s" "total_out" = some to_) ∧
    readField? prog.tags s.mem (.ptr iw.stBid 0) "inflate_state" "head" = some .null ∧
    readField? prog.tags s.mem (.ptr streamBid 0) "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags s.mem (.ptr streamBid 0) "z_stream_s" "avail_in" = some availInBv.toNat ∧
    readField? prog.tags s.mem (.ptr streamBid 0) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags s.mem (.ptr streamBid 0) "z_stream_s" "avail_out" = some availOutBv.toNat ∧
    lenBv.toNat + availInBv.toNat ≤ len0Bv.toNat ∧
    leftBv.toNat + availOutBv.toNat ≤ left0Bv.toNat ∧
    (len0Bv.toNat > 0 →
      ∃ srcB srcOff, source = .ptr srcB srcOff ∧
        nextIn = .ptr srcB (Int64.ofInt (srcOff.toInt + (len0Bv.toNat - (lenBv.toNat + availInBv.toNat)))) ∧
        Readable s.mem nextIn (lenBv.toNat + availInBv.toNat) ∧
        srcB ≠ streamBid ∧ srcB ≠ iw0.stBid ∧
        (∀ wb, iw.win? = some wb → srcB ≠ wb) ∧
        (left0Bv.toNat > 0 → PtrBlock dest1 ≠ some srcB)) ∧
    (left0Bv.toNat = 0 → iw.win? = none) ∧
    (left0Bv.toNat > 0 →
      ∃ dstB dstOff, dest1 = .ptr dstB dstOff ∧
        nextOut = .ptr dstB (Int64.ofInt (dstOff.toInt + (left0Bv.toNat - (leftBv.toNat + availOutBv.toNat)))) ∧
        Writable s.mem nextOut (leftBv.toNat + availOutBv.toNat) ∧
        dstB ≠ streamBid ∧ dstB ≠ iw0.stBid ∧
        (∀ wb, iw.win? = some wb → dstB ≠ wb)) ∧
    LocalEffect s0.mem s.mem s0.os s.os []
      (fun b => b = streamBid ∨ b = iw0.stBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest1 = some b))
      (fun b => iw.win? = some b)
      (fun _ => False)

private def uncompress2ZAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  annotateCStmt
    { stkVars := ["stream"]
      loops := fun i => if i = 0 then
          some ⟨uncompress2ZLoopInv prog gEnv m0 os0, uncompress2ZMeas prog.tags⟩
        else none }
    uncomprTU_fn_uncompress2_z.body

private theorem uncompress2ZAnn_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (uncompress2ZAnn prog gEnv m0 os0).erase = uncomprTU_fn_uncompress2_z.body :=
  erase_annotateCStmt _ _

private theorem uncompress2ZMeas_eq {tags : TypeEnv} {s : SymState}
    {streamBid : BlockId} {lenBv leftBv : BitVec IntKind.u64.bits}
    {errBv : BitVec IntKind.i32.bits} {dest1 source destLen sourceLen : Val}
    {availIn availOut : Nat}
    (hstk : s.stack = [("stream", streamBid, zStreamTypedefTy)])
    (hregs : s.regs =
      [("left", .int .u64 leftBv, zSizeTTy),
       ("len", .int .u64 lenBv, zSizeTTy),
       ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
       ("err", .int .i32 errBv, .int .i32),
       ("sourceLen", sourceLen, zSizeTPtrTy),
       ("source", source, constBytefPtrTy),
       ("destLen", destLen, zSizeTPtrTy),
       ("dest", dest1, bytefPtrTy)])
    (hai : readNatField? tags s.mem (.ptr streamBid 0) "z_stream_s" "avail_in" = some availIn)
    (hao : readNatField? tags s.mem (.ptr streamBid 0) "z_stream_s" "avail_out" = some availOut) :
    uncompress2ZMeas tags s = lenBv.toNat + availIn + leftBv.toNat + availOut := by
  simp [uncompress2ZMeas, hstk, hregs, hai, hao]

private theorem sizeofTy_zStream (tags : TypeEnv) (h : tags = (progOfTUs Zlib.allFiles).tags) :
    sizeofTy tags zStreamTypedefTy = 112 := by
  rw [h, ← sizeofTy_unqual]; exact sizeofTy_z_stream_s

private theorem alignofTy_zStream (tags : TypeEnv) (h : tags = (progOfTUs Zlib.allFiles).tags) :
    alignofTy tags zStreamTypedefTy = 8 := by
  rw [h, ← alignofTy_unqual]; exact alignofTy_z_stream_s

private theorem coerceCallArgs_inflateInit_ {m : Mem} {sb vb : BlockId} {ssz : BitVec IntKind.i32.bits} :
    Sem.coerceCallArgs m (Zlib.Inflate.inflateTU_fn_inflateInit_.params.map (·.ty)) false
      [(.ptr sb 0, .ptr zStreamTypedefTy),
       (.ptr vb 0, .ptr (.const_ (.int .i8))),
       (.int .i32 ssz, .int .i32)] =
      some [.ptr sb 0, .ptr vb 0, .int .i32 ssz] := by
  have h1 := coerceCallArgs_of_valScalarTyped (m := m)
    (params := Zlib.Inflate.inflateTU_fn_inflateInit_.params)
    (args := [.ptr sb 0, .ptr vb 0, .int .i32 ssz]) rfl (by
      intro pv hpv
      simp only [Zlib.Inflate.inflateTU_fn_inflateInit_, List.zip, List.zipWith,
        List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl
      · exact Or.inr ⟨sb, 0, rfl⟩
      · exact Or.inr ⟨vb, 0, rfl⟩
      · exact ⟨ssz, rfl⟩)
  unfold Sem.coerceCallArgs at h1 ⊢
  simpa [Zlib.Inflate.inflateTU_fn_inflateInit_] using h1

private theorem coerceCallArgs_inflate {m : Mem} {sb : BlockId} {fl : BitVec IntKind.i32.bits} :
    Sem.coerceCallArgs m (Zlib.Inflate.inflateTU_fn_inflate.params.map (·.ty)) false
      [(.ptr sb 0, .ptr zStreamTypedefTy), (.int .i32 fl, .int .i32)] =
      some [.ptr sb 0, .int .i32 fl] := by
  have h1 := coerceCallArgs_of_valScalarTyped (m := m)
    (params := Zlib.Inflate.inflateTU_fn_inflate.params)
    (args := [.ptr sb 0, .int .i32 fl]) rfl (by
      intro pv hpv
      simp only [Zlib.Inflate.inflateTU_fn_inflate, List.zip, List.zipWith,
        List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl
      · exact Or.inr ⟨sb, 0, rfl⟩
      · exact ⟨fl, rfl⟩)
  unfold Sem.coerceCallArgs at h1 ⊢
  simpa [Zlib.Inflate.inflateTU_fn_inflate] using h1

private theorem coerceCallArgs_inflateEnd {m : Mem} {sb : BlockId} :
    Sem.coerceCallArgs m (Zlib.Inflate.inflateTU_fn_inflateEnd.params.map (·.ty)) false
      [(.ptr sb 0, .ptr zStreamTypedefTy)] =
      some [.ptr sb 0] := by
  have h1 := coerceCallArgs_of_valScalarTyped (m := m)
    (params := Zlib.Inflate.inflateTU_fn_inflateEnd.params)
    (args := [.ptr sb 0]) rfl (by
      intro pv hpv
      simp only [Zlib.Inflate.inflateTU_fn_inflateEnd, List.zip, List.zipWith,
        List.mem_singleton] at hpv
      subst hpv; exact Or.inr ⟨sb, 0, rfl⟩)
  unfold Sem.coerceCallArgs at h1 ⊢
  simpa [Zlib.Inflate.inflateTU_fn_inflateEnd] using h1

private theorem bv_u32_neg1_toNat :
    (BitVec.ofInt IntKind.u32.bits (-1)).toNat = 4294967295 := by decide

/-- Fold `mutRanges` into `mutBlocks` and weaken `mb` / `alloced` in a `LocalEffect`. -/
private theorem localEffect_fold_mr {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb1 mb2 a1 a2 f : BlockId → Prop}
    (heff : LocalEffect m m' os os' mr mb1 a1 f)
    (hmb : ∀ b, (m.blocks b).isSome = true → (TouchesBlock mr b ∨ mb1 b) → mb2 b)
    (ha : ∀ b, m.blocks b = none → a1 b → a2 b) :
    LocalEffect m m' os os' [] mb2 a2 f := by
  rcases heff with ⟨hnext, hos, hp, hm, hfr, hal⟩
  refine ⟨hnext, hos, ?_, ?_, hfr, ?_⟩
  · intro b hs _ hnm2 hnf
    have hnot : ¬ TouchesBlock mr b ∧ ¬ mb1 b :=
      not_or.mp (fun htm => hnm2 (hmb b hs htm))
    exact hp b hs hnot.1 hnot.2 hnf
  · intro b blk hb htm2 hnf
    by_cases htm1 : TouchesBlock mr b ∨ mb1 b
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb htm1 hnf
      refine ⟨blk', hb', hmeta, fun hnm2 => ?_⟩
      exfalso; exact hnm2 (hmb b (by simp [hb]) htm1)
    · have hnot1 := not_or.mp htm1
      have heq := hp b (by simp [hb]) hnot1.1 hnot1.2 hnf
      exact ⟨blk, heq.trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩
  · intro b blk hnone hsome
    obtain ⟨h1, h2, hdisj⟩ := hal b blk hnone hsome
    exact ⟨h1, h2, hdisj.imp id fun ⟨ha1, hk, hperm⟩ => ⟨ha b hnone ha1, hk, hperm⟩⟩

/-- Uniqueness of `iw.win?` from two `InflateStateInv` witnesses on the same stream. -/
private theorem inflateStateInv_win_unique {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {iw1 iw2 : InflateWitness}
    (h1 : InflateStateInv tags gEnv m strmPtr iw1)
    (h2 : InflateStateInv tags gEnv m strmPtr iw2) :
    iw1.stBid = iw2.stBid ∧ iw1.win? = iw2.win? := by
  have hst1 := h1.2.2.1
  have hst2 := h2.2.2.1
  rw [hst1] at hst2
  injection hst2 with hptr
  injection hptr with hst_eq _
  refine ⟨hst_eq, ?_⟩
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin1⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin2⟩
  cases hw1 : iw1.win? <;> cases hw2 : iw2.win?
  · rfl
  · rename_i wb2
    simp only [hw1] at hwin1; simp only [hw2, ← hst_eq] at hwin2
    rw [hwin1.1] at hwin2; cases hwin2.2.2.1
  · rename_i wb1
    simp only [hw1] at hwin1; simp only [hw2, ← hst_eq] at hwin2
    rw [hwin2.1] at hwin1; cases hwin1.2.2.1
  · rename_i wb1 wb2
    simp only [hw1] at hwin1; simp only [hw2, ← hst_eq] at hwin2
    have heq := hwin1.2.2.1.symm.trans hwin2.2.2.1
    injection heq with hpeq; injection hpeq with hweq _
    rw [hweq]

private theorem localEffect_none_of_post_none {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a : BlockId → Prop}
    (heff : LocalEffect m1 m2 os1 os2 mr mb a (fun _ => False))
    {b : BlockId} (hn : (m2.blocks b).isNone = true) : (m1.blocks b).isNone = true := by
  cases hb1 : m1.blocks b with
  | none => rfl
  | some blk1 =>
    exfalso
    by_cases htm : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk2, hb2, _⟩ := heff.2.2.2.1 b blk1 hb1 htm id
      rw [hb2] at hn; cases hn
    · have hnot := not_or.mp htm
      have heq := heff.2.2.1 b (by simp [hb1]) hnot.1 hnot.2 id
      rw [heq, hb1] at hn; cases hn

private theorem inflateStateInv_wsize_zero_of_win_none {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {iw : InflateWitness}
    (hinv : InflateStateInv tags gEnv m strmPtr iw) (hnone : iw.win? = none)
    {ws : Nat} (hws : readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "wsize" = some ws) :
    ws = 0 := by
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨_, _, wsize, _, _, _, _, _, _, _, hwsize, _, _, _, _, _, _, _, _, _, _, hwin⟩
  simp only [hnone] at hwin
  rw [hwsize] at hws
  injection hws with hweq
  rw [← hweq, hwin.2.1]

/-- Extract `total_in` and `total_out` initialization from `InflateStateInv` + `InflateAccumulatorsInit`. -/
private theorem inflateAccumulators_totals {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {iw : InflateWitness}
    (hinv : InflateStateInv tags gEnv m strmPtr iw)
    (hacc : ∀ wrap, readIntField? tags m (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap →
      InflateAccumulatorsInit tags m strmPtr wrap) :
    (∃ ti, readNatField? tags m strmPtr "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? tags m strmPtr "z_stream_s" "total_out" = some to_) := by
  rcases hinv.2.2.2.2.2.2.2.2.2.1 with ⟨wrap, hwrap, _⟩
  have ha := hacc wrap hwrap
  exact ⟨ha.1, ha.2.1⟩

private theorem uncompress2_z_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    vcFn prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi) uncomprTU_fn_uncompress2_z
      (uncompress2ZAnn prog gEnv m0 os0)
      (Uncompress2ZPre prog gEnv m0 os0) (Uncompress2ZPost prog gEnv m0 os0) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  intro m os args _ _ hpre
  rcases hpre with ⟨hlib0, dest, destLen, source, sourceLen, rfl, hdest_ptr, hsrc_ptr,
    hsrcLen_tc, hdstLen_tc, hdj_d_dl, hdj_d_s, hdj_d_sl, hdj_dl_s, hdj_dl_sl, hdj_s_sl,
    hsrc_rd, hdst_wr⟩
  let cfg : AnnConfig :=
    { stkVars := ["stream"]
      loops := fun i => if i = 0 then
          some ⟨uncompress2ZLoopInv prog gEnv m0 os0, uncompress2ZMeas prog.tags⟩
        else none }
  change vcStmt prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi)
    (prog.fnStatics "uncompress2_z" ++ prog.globalEnv) (.int .i32)
    (fnEntryPost uncomprTU_fn_uncompress2_z (Uncompress2ZPost prog gEnv m0 os0)
      m os [dest, destLen, source, sourceLen])
    (fnEntryState uncomprTU_fn_uncompress2_z m os [dest, destLen, source, sourceLen])
    (annotateCStmt cfg uncomprTU_fn_uncompress2_z.body)
  rw [h.prog_fnStatics_uncompress2_z, List.nil_append]
  dsimp only [cfg, uncomprTU_fn_uncompress2_z, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.contains, List.elem, List.any, List.zip, List.zipWith, List.take,
    List.reverse, List.reverseAux, List.map, List.length, String.reduceBEq,
    Bool.false_eq_true, Bool.or_false, ↓reduceIte]
  vc_unfold_to_loop
  -- 1. `z_stream stream;` (stackDecl)
  have hsz_zs : max 1 (sizeofTy prog.tags zStreamTypedefTy) < ptrDiffLimit := by
    rw [sizeofTy_zStream prog.tags h.base.prog_tags_eq]; decide
  have hal_zs : 0 < max 1 (alignofTy prog.tags zStreamTypedefTy) := by
    rw [alignofTy_zStream prog.tags h.base.prog_tags_eq]; decide
  refine ⟨hsz_zs, hal_zs, fun streamBid hle_s base_s hba_s => ?_⟩
  let m1 := allocAt m streamBid hle_s (max 1 (sizeofTy prog.tags zStreamTypedefTy))
    (max 1 (alignofTy prog.tags zStreamTypedefTy)) .rw .stack base_s (fun _ => .undef)
    hsz_zs hal_zs hba_s
  have hslot_s : StackSlotExt [streamBid] m m1 := stackSlotExt_allocAt hle_s hsz_zs hal_zs hba_s
  have ⟨hm0_s, herr_s, hlib1_fn⟩ := allocAt_fresh_libGlobals hlib0 hle_s
  have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := hlib1_fn hsz_zs hal_zs hba_s
  have hstream_stk1 : ∃ sblk, m1.blocks streamBid = some sblk ∧ sblk.kind = .stack :=
    ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩
  have hsz_zs_eq : max 1 (sizeofTy prog.tags zStreamTypedefTy) = max 1 (sizeofTy prog.tags zStreamSchema.ty) := by
    rw [← sizeofTy_unqual prog.tags zStreamTypedefTy]; rfl
  have hal_zs_eq : max 1 (alignofTy prog.tags zStreamTypedefTy) = max 1 (alignofTy prog.tags zStreamSchema.ty) := by
    rw [← alignofTy_unqual prog.tags zStreamTypedefTy]; rfl
  have hstruct1 : StructAt prog.tags m1 streamBid 0 zStreamSchema true FieldVals.empty := by
    have hs := StructAt.of_allocAt (tags := prog.tags) (m := m) (bid := streamBid) hle_s
      (base := base_s) (kind := .stack) (init := fun _ => .undef)
      (zStreamLayoutOK_of_init h)
      (by rwa [← hsz_zs_eq]) (by rwa [← hal_zs_eq]) (by rwa [← hal_zs_eq])
    simpa only [m1, hsz_zs_eq, hal_zs_eq] using hs
  -- Helper for early Z_STREAM_ERROR return (when nothing in m was modified)
  have hearly_err : ∀ rv : BitVec IntKind.i32.bits,
      Uncompress2ZPost prog gEnv m0 os0 m os [dest, destLen, source, sourceLen]
        (.int .i32 rv) (m1.freeStack [streamBid]) os := by
    intro rv
    have heff : LocalEffect m (m1.freeStack [streamBid]) os os []
        (Uncompress2ZMut m dest destLen sourceLen) (fun _ => False) (fun _ => False) :=
      localEffect_freeStack hslot_s (LocalEffect.refl m1 os)
        (fun b hb => by simp only [List.mem_singleton] at hb; subst b; exact hstream_stk1)
        (fun _ _ hf => False.elim hf)
    have hblks_eq : ∀ b, (m1.freeStack [streamBid]).blocks b = m.blocks b := by
      intro b
      by_cases hbm : b = streamBid
      · subst b
        obtain ⟨sblk, hsblk, hsk⟩ := hstream_stk1
        rw [freeStack_blocks_mem_stack m1 [streamBid] (List.mem_singleton_self _) hsblk hsk,
          m.fresh streamBid hle_s]
      · rw [freeStack_blocks_not_mem m1 [streamBid] (by simpa using hbm),
          hslot_s.agree b (by simpa using hbm)]
    refine ⟨rfl, libGlobalsOk_of_blocks_eq hlib0 hblks_eq, dest, destLen, source, sourceLen, rv,
      rfl, rfl, heff, ?_, ?_⟩
    · rcases hsrc_rd with rfl | ⟨len0, hrd, _⟩
      · exact Or.inl rfl
      · cases sourceLen with
        | ptr slb sloff => exact Or.inr ⟨len0, by rw [readU64?_congr_block (hblks_eq slb)]; exact hrd⟩
        | _ => cases hrd
    · rcases hdst_wr with rfl | ⟨left0, hrd, _⟩
      · exact Or.inl rfl
      · cases destLen with
        | ptr dlb dloff => exact Or.inr ⟨left0, by rw [readU64?_congr_block (hblks_eq dlb)]; exact hrd⟩
        | _ => cases hrd
  -- Remaining declarations (`err`, `max`, `len`, `left`)
  refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, ⟨by decide, by decide⟩,
    by rw [← sizeofTy_unqual]; change max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit; rw [sizeofTy_int]; decide,
    by rw [← alignofTy_unqual]; change 0 < max 1 (alignofTy prog.tags (.int .u32)); rw [alignofTy_int]; decide,
    ⟨_, rfl⟩, fun maxBv hmaxBv => ?_⟩
  have hmax_eq : BitVec.ofInt IntKind.u32.bits
      (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt)).toInt =
      BitVec.ofInt IntKind.u32.bits (-1) := by decide
  rw [hmax_eq] at hmaxBv; subst hmaxBv
  have hsz_u64 : max 1 (sizeofTy prog.tags zSizeTTy) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; change max 1 (sizeofTy prog.tags (.int .u64)) < ptrDiffLimit; rw [sizeofTy_int]; decide
  have hal_u64 : 0 < max 1 (alignofTy prog.tags zSizeTTy) := by
    rw [← alignofTy_unqual]; change 0 < max 1 (alignofTy prog.tags (.int .u64)); rw [alignofTy_int]; decide
  refine ⟨hsz_u64, hal_u64, hsz_u64, hal_u64, ?_⟩
  -- 2. Early-exit guard
  vc_unfold_to_loop
  rcases hsrcLen_tc with rfl | hsrcLen_cell
  · vc_unfold_to_loop
    have h10 : (1 : BitVec IntKind.i32.bits) ≠ 0 := by decide
    simp only [ne_eq, h10, not_false_eq_true, not_true_eq_false, forall_const, false_implies, and_true]
    vc_unfold_to_loop
    refine ⟨by decide, hearly_err _⟩
  · rcases hsrcLen_cell with ⟨slb, sloff, slblk, rfl, hsl_blk, hsl_perm, hsl_in, hsl_al⟩
    have hsl_ne_s : slb ≠ streamBid :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hsl_blk) hle_s)
    have hsl_blk1 : m1.blocks slb = some slblk := hslot_s.blocks_eq_of_some hsl_blk
    have hsrcLen_cell_m : TypedCell prog.tags m (.ptr slb sloff) (.int .u64) :=
      ⟨slb, sloff, slblk, rfl, hsl_blk, hsl_perm, hsl_in, hsl_al⟩
    rcases hsrc_rd with hbad | ⟨len0, hsl_u64, hsrc_ok⟩
    · cases hbad
    obtain ⟨len0Bv, hlen0_nat, hsl_rv⟩ := readVal_u64_of_readU64? prog.tags (ty := zSizeTTy) rfl hsl_u64
    have hsl_rv1 : Sem.readVal prog.tags m1 slb sloff zSizeTTy = some (.int .u64 len0Bv) := by
      rw [readVal_eq_of_blocks_eq prog.tags (hslot_s.agree slb (by simpa using hsl_ne_s))]
      exact hsl_rv
    -- Helper for body AFTER guard passes
    have hafter_guard :
        ∀ (dlb : BlockId) (dloff : Int64) (dlblk : Block) (left0Bv : BitVec IntKind.u64.bits),
          destLen = .ptr dlb dloff →
          m.blocks dlb = some dlblk →
          dlblk.perm = .rw →
          Mem.inBounds dlblk dloff (sizeofTy prog.tags (.int .u64)) = true →
          Mem.isAligned dlblk dloff (alignofTy prog.tags (.int .u64)) = true →
          Sem.readVal prog.tags m dlb dloff zSizeTTy = some (.int .u64 left0Bv) →
          (len0Bv.toNat = 0 ∨ (∃ srcB srcOff, source = .ptr srcB srcOff ∧ Readable m source len0Bv.toNat)) →
          (left0Bv.toNat = 0 ∨ (∃ dstB dstOff, dest = .ptr dstB dstOff ∧ Writable m dest left0Bv.toNat)) →
          vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
            prog.globalEnv (.int .i32)
            { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                [dest, .ptr dlb dloff, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
              onBreak := fun _ => False
              onContinue := fun _ => False
              onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                [dest, .ptr dlb dloff, source, .ptr slb sloff] rv m' os'
              onGoto := fun _ _ => False }
            { regs := [("left", .undef, zSizeTTy), ("len", .undef, zSizeTTy),
                ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                ("err", .undef, .int .i32),
                ("sourceLen", .ptr slb sloff, zSizeTPtrTy),
                ("source", source, constBytefPtrTy),
                ("destLen", .ptr dlb dloff, zSizeTPtrTy),
                ("dest", dest, bytefPtrTy)],
              stack := [("stream", streamBid, zStreamTypedefTy)],
              mem := m1, os := os }
            (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
             | .block (_ :: _ :: _ :: _ :: _ :: rest) => rest
             | _ => []) := by
      intro dlb dloff dlblk left0Bv hdl_eq hdl_blk hdl_perm hdl_in hdl_al hdl_rv hsrc_guard hdst_guard
      subst hdl_eq
      have hdl_ne_s : dlb ≠ streamBid :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdl_blk) hle_s)
      have hdl_blk1 : m1.blocks dlb = some dlblk := hslot_s.blocks_eq_of_some hdl_blk
      have hdl_rv1 : Sem.readVal prog.tags m1 dlb dloff zSizeTTy = some (.int .u64 left0Bv) := by
        rw [readVal_eq_of_blocks_eq prog.tags (hslot_s.agree dlb (by simpa using hdl_ne_s))]
        exact hdl_rv
      have hdl_u64 : readU64? m (.ptr dlb dloff) = some left0Bv.toNat :=
        readU64?_of_readVal_u64 rfl hdl_rv
      have hdl_cell_m : TypedCell prog.tags m (.ptr dlb dloff) (.int .u64) :=
        ⟨dlb, dloff, dlblk, rfl, hdl_blk, hdl_perm, hdl_in, hdl_al⟩
      have hdl_ne_sl : dlb ≠ slb := by
        intro heq; subst heq; exact hdj_dl_sl dlb rfl rfl
      dsimp only [cfg, uncomprTU_fn_uncompress2_z, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
      -- `len = *sourceLen; left = *destLen;`
      vc_unfold_to_loop
      vc_unfold_to_loop
      vc_unfold_to_loop
      unfold vcReadDerefPlace
      simp only [CTy.unqual]
      refine ⟨by decide, ⟨slblk, hsl_blk1⟩, (fun _ h => nomatch h), ?_⟩
      rw [hsl_rv1]
      vc_unfold_to_loop
      refine ⟨⟨len0Bv, rfl⟩, fun _ heq => ?_⟩
      subst heq
      vc_unfold_to_loop
      vc_unfold_to_loop
      unfold vcReadDerefPlace
      simp only [CTy.unqual]
      refine ⟨by decide, ⟨dlblk, hdl_blk1⟩, (fun _ h => nomatch h), ?_⟩
      rw [hdl_rv1]
      vc_unfold_to_loop
      refine ⟨⟨left0Bv, rfl⟩, fun _ heq => ?_⟩
      subst heq
      -- Continuation after `if (left == 0 && dest == Z_NULL) dest = (Bytef *)&stream.reserved;`
      have hafter_dest_fix : ∀ dest1 : Val,
          (dest1 = .null ∨ ∃ db doff, dest1 = .ptr db doff) →
          (left0Bv.toNat > 0 → dest1 = dest) →
          vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
            prog.globalEnv (.int .i32)
            { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                [dest, .ptr dlb dloff, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
              onBreak := fun _ => False
              onContinue := fun _ => False
              onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                [dest, .ptr dlb dloff, source, .ptr slb sloff] rv m' os'
              onGoto := fun _ _ => False }
            { regs := [("left", .int .u64 left0Bv, zSizeTTy),
                ("len", .int .u64 len0Bv, zSizeTTy),
                ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                ("err", .undef, .int .i32),
                ("sourceLen", .ptr slb sloff, zSizeTPtrTy),
                ("source", source, constBytefPtrTy),
                ("destLen", .ptr dlb dloff, zSizeTPtrTy),
                ("dest", dest1, bytefPtrTy)],
              stack := [("stream", streamBid, zStreamTypedefTy)],
              mem := m1, os := os }
            (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
             | .block (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest) => rest
             | _ => []) := by
        intro dest1 hdest1_ptr hdest1_eq
        dsimp only [cfg, uncomprTU_fn_uncompress2_z, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
        simp only [List.contains, List.elem, List.any, String.reduceBEq, Nat.reduceBEq,
          Bool.false_eq_true, Bool.or_false, Bool.or_true, ↓reduceIte, beq_self_eq_true]
        -- 3. `stream.next_in = (const Bytef *)source;`
        vc_unfold_to_loop
        vc_member_write
        vc_unfold_to_loop
        have hsrc_cast : vcCast m1 constBytefPtrTy source
            (fun cv _ => cv = source ∧ ValScalarTyped constBytefPtrTy cv) := by
          rcases hsrc_ptr with rfl | ⟨sb, soff, rfl⟩
          · simp [vcCast_null, vcPureCast?, CTy.unqual, ValScalarTyped]
          · simp [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped]
        refine vcCast_mono hsrc_cast (fun cv _ ⟨hcv_eq, hcv_vt⟩ => ?_)
        subst hcv_eq
        vc_member_write
        vc_unfold_to_loop
        refine ⟨hcv_vt, fun m2 hmut12 hs2 _ => ?_⟩
        -- 4. `stream.avail_in = 0;`
        vc_member_write
        vc_unfold_to_loop
        vc_member_write
        vc_unfold_to_loop
        refine ⟨⟨_, rfl⟩, fun m3 hmut23 hs3 _ => ?_⟩
        -- 5. `stream.zalloc = (alloc_func)0;`
        vc_member_write
        vc_unfold_to_loop
        vc_member_write
        vc_unfold_to_loop
        refine ⟨Or.inl rfl, fun m4 hmut34 hs4 _ => ?_⟩
        -- 6. `stream.zfree = (free_func)0;`
        vc_member_write
        vc_unfold_to_loop
        vc_member_write
        vc_unfold_to_loop
        refine ⟨Or.inl rfl, fun m5 hmut45 hs5 _ => ?_⟩
        -- 7. `stream.opaque = (voidpf)0;`
        vc_member_write
        vc_unfold_to_loop
        vc_member_write
        vc_unfold_to_loop
        refine ⟨Or.inl rfl, fun m6 hmut56 hs6 _ => ?_⟩
        -- Aggregate LocalEffect m1 -> m6 (only mutated `streamBid`)
        have heff11 : LocalEffect m1 m1 os os [] (fun b => b = streamBid) (fun _ => False) (fun _ => False) :=
          (LocalEffect.refl m1 os).mono (fun _ _ h => h) (fun _ h => h) (fun _ h => False.elim h) (fun _ h => False.elim h)
        have heff12 := heff11.step_memMutRange_gen hmut12 (by rcases hstream_stk1 with ⟨b, hb, _⟩; simp [hb]) (Or.inl rfl)
        have heff13 := heff12.step_memMutRange_gen hmut23 (by rcases hs2.cell with ⟨b, hb, _⟩; simp [hb]) (Or.inl rfl)
        have heff14 := heff13.step_memMutRange_gen hmut34 (by rcases hs3.cell with ⟨b, hb, _⟩; simp [hb]) (Or.inl rfl)
        have heff15 := heff14.step_memMutRange_gen hmut45 (by rcases hs4.cell with ⟨b, hb, _⟩; simp [hb]) (Or.inl rfl)
        have heff16 := heff15.step_memMutRange_gen hmut56 (by rcases hs5.cell with ⟨b, hb, _⟩; simp [hb]) (Or.inl rfl)
        have hlib6 : LibGlobalsOk prog gEnv m0 os0 m6 os :=
          memMutRange_libGlobalsOk (memMutRange_libGlobalsOk (memMutRange_libGlobalsOk
            (memMutRange_libGlobalsOk (memMutRange_libGlobalsOk hlib1 hmut12 hm0_s herr_s)
              hmut23 hm0_s herr_s) hmut34 hm0_s herr_s) hmut45 hm0_s herr_s) hmut56 hm0_s herr_s
        -- 8. `err = inflateInit_(&stream, "1.4.0.1-motley", (int)sizeof(z_stream));`
        vc_unfold_to_loop
        have hgl_ii : prog.globalEnv.lookup "inflateInit_" = none := by
          rw [h.globalEnv_eq]; exact h.base.gEnv_lookup_none "inflateInit_" (by decide)
        have hen_ii : Sem.enumConst? prog.tags "inflateInit_" = none := by
          rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
        rw [hgl_ii, hen_ii, h.prog_fnProtos_inflateInit_]
        vc_unfold_to_loop
        have hspec_ii : (uncompress2ZSpecs hi).toContracts "inflateInit_" = some hi.inflateInit_.spec.toContract := by
          simp [uncompress2ZSpecs, SpecEnv.toContracts, hi.inflateEnd.sym_eq, hi.inflate.sym_eq,
            hi.inflateInit_.sym_eq, Zlib.Inflate.inflateTU_fn_inflateEnd,
            Zlib.Inflate.inflateTU_fn_inflate, Zlib.Inflate.inflateTU_fn_inflateInit_]
        rw [hspec_ii]
        refine ⟨by rw [hi.inflateInit_.variadic_eq]; rfl,
          by rw [hi.inflateInit_.retTy_eq]; rfl,
          by rw [hi.inflateInit_.paramTys_eq]; rfl,
          rfl, ?_⟩
        vc_unfold_to_loop
        refine ⟨by decide, fun verBid hver_le base_v => ?_⟩
        let m_ver := allocAt m6 verBid hver_le ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base_v
          (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)
        obtain ⟨hro_ver, hopt_ver⟩ := zlibVersion_strLit_optCString hver_le (by decide) (base := base_v)
        have heff1_ver : LocalEffect m1 m_ver os os [] (fun b => b = streamBid) (fun _ => False) (fun _ => False) :=
          heff16.step_roExt_gen hro_ver
        have hlib_ver : LibGlobalsOk prog gEnv m0 os0 m_ver os := roExt_libGlobalsOk hlib6 hro_ver
        have hs_ver : StructAt prog.tags m_ver streamBid 0 zStreamSchema true _ :=
          hs6.of_roExt hro_ver
        have hco_ii : Sem.coerceCallArgs m_ver hi.inflateInit_.spec.paramTys hi.inflateInit_.spec.variadic
            [(.ptr streamBid 0, .ptr zStreamTypedefTy),
             (.ptr verBid 0, .ptr (.const_ (.int .i8))),
             (.int .i32 (BitVec.ofInt IntKind.i32.bits (Int.ofNat (sizeofTy prog.tags zStreamTypedefTy))), .int .i32)] =
            some [.ptr streamBid 0, .ptr verBid 0,
              .int .i32 (BitVec.ofInt IntKind.i32.bits (Int.ofNat (sizeofTy prog.tags zStreamTypedefTy)))] := by
          rw [hi.inflateInit_.paramTys_eq, hi.inflateInit_.variadic_eq]
          exact coerceCallArgs_inflateInit_
        rw [hco_ii]
        dsimp only
        refine ⟨?_, ?_⟩
        · -- Precondition `InflateInitPre`
          rw [hi.inflateInit_.pre_eq]
          refine ⟨hlib_ver, .ptr streamBid 0, .ptr verBid 0, _, rfl, hopt_ver,
            Or.inr ⟨streamBid, 0, rfl, structAt_to_typedCell_zStream hs_ver, hm0_s, herr_s, ?_, ?_⟩⟩
          · refine ⟨.null, ?_, Or.inl rfl⟩
            have hz := hs_ver.readField (fld := "zalloc") rfl (by simp [FieldVals.set])
            unfold readField?
            have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome (f := ⟨"zalloc", 64,
              .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
                [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩)
              (by simp [zStreamSchema])
            simp only [zStreamSchema] at hfl
            dsimp only [bind, Option.bind]
            rw [hfl]; exact hz
          · refine ⟨.null, ?_, Or.inl rfl⟩
            have hz := hs_ver.readField (fld := "zfree") rfl (by simp [FieldVals.set])
            unfold readField?
            have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome (f := ⟨"zfree", 72,
              .typedef "free_func" (.fnPtr .void [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
              (by simp [zStreamSchema])
            simp only [zStreamSchema] at hfl
            dsimp only [bind, Option.bind]
            rw [hfl]; exact hz
        · -- Postcondition `FrozenInflateInitPost`
          intro rv_ii m_ii os_ii hpost_ii
          rw [hi.inflateInit_.post_eq] at hpost_ii
          rcases hpost_ii with ⟨⟨hos_ii, hlib_ii, strmP, verP, sszP, r_ii, hargs_ii, hret_ii,
            hstk_ii, hii_cases⟩, strmP2, mr_ii, mb_ii, alloc_ii, hhd_ii, heff_ii, hmut_ii, halloc_ii⟩
          injection hargs_ii with hs_eq _
          subst hs_eq; subst hos_ii; subst hret_ii
          simp only [List.head?_cons, Option.some.injEq] at hhd_ii; subst hhd_ii
          -- `err = rv_ii;`
          vc_unfold_to_loop
          vc_bind
          -- 9. `if (err != Z_OK) return err;`
          vc_unfold_to_loop
          vc_branch
          · -- Error branch: `r_ii ≠ 0`, return `r_ii`
            intro hr_ne
            have hr_int_ne : r_ii.toInt ≠ 0 := by
              intro hz; apply hr_ne
              have : r_ii = BitVec.ofInt IntKind.i32.bits r_ii.toInt := by simp
              rw [hz] at this; exact this
            rcases hii_cases with ⟨hr0, _⟩ | ⟨_, _, _, hnhl_ii⟩
            · exact False.elim (hr_int_ne hr0)
            have heff_ii_clean : LocalEffect m_ver m_ii os os [] (fun b => b = streamBid)
                (fun _ => False) (fun _ => False) := by
              refine localEffect_fold_mr heff_ii
                (fun b _ htm => by have := hmut_ii b htm; simp [PtrBlock] at this; exact this)
                (fun b hnone ha => ?_)
              exfalso
              rcases heff_ii with ⟨_, _, _, _, _, hal⟩
              -- From alloc_ii, b must be in m_ii? Not necessarily; check via hal or hnhl_ii:
              obtain ⟨_, _, _, _, _, iw_bad, _, hinv_bad, rfl⟩ := halloc_ii b ha
              obtain ⟨blk_h, hb_h, hk_h, _⟩ := hinv_bad.owned_heap iw_bad.stBid (by simp [InflateWitness.ownedList])
              rcases hnhl_ii iw_bad.stBid blk_h hb_h hk_h with hs_ver_some | hf
              · rw [hnone] at hs_ver_some; cases hs_ver_some
              · exact hf
            have heff1_ii : LocalEffect m1 m_ii os os [] (fun b => b = streamBid)
                (fun _ => False) (fun _ => False) := by
              have htr := heff1_ver.trans heff_ii_clean
              exact htr.mono (fun _ _ h => by simp at h) (fun _ h => by simp at h)
                (fun b h => by rcases h with h1 | h2 | ⟨_, hf⟩; exact h1; exact h2; exact False.elim hf)
                (fun b h => by rcases h with ⟨hf, _⟩ | hf <;> exact False.elim hf)
            have hstk_ii_s : ∃ blk, m_ii.blocks streamBid = some blk ∧ blk.kind = .stack := by
              obtain ⟨sblk, hsblk, hsk⟩ := hstream_stk1
              obtain ⟨blk', hb', hmeta, _⟩ := heff1_ii.2.2.2.1 streamBid sblk hsblk (Or.inr rfl) id
              exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
            have heff_ret : LocalEffect m (m_ii.freeStack [streamBid]) os os []
                (Uncompress2ZMut m dest (.ptr dlb dloff) (.ptr slb sloff))
                (fun _ => False) (fun _ => False) :=
              localEffect_freeStack hslot_s heff1_ii
                (fun b hb => by simp only [List.mem_singleton] at hb; subst b; exact hstk_ii_s)
                (fun b hs heq => by subst heq; rw [m.fresh streamBid hle_s] at hs; cases hs)
            have hlib_ret : LibGlobalsOk prog gEnv m0 os0 (m_ii.freeStack [streamBid]) os := by
              have hdrop_eq : ∀ b, (m_ii.freeStack [streamBid]).blocks b = (dropBlks m_ii [streamBid]).blocks b := by
                intro b
                by_cases hbm : b = streamBid
                · subst b; obtain ⟨blk', hb', hk'⟩ := hstk_ii_s
                  rw [freeStack_blocks_mem_stack m_ii [streamBid] (List.mem_singleton_self _) hb' hk',
                    dropBlks_blocks_mem m_ii [streamBid] (List.mem_singleton_self _)]
                · rw [freeStack_blocks_not_mem m_ii [streamBid] (by simpa using hbm),
                    dropBlks_blocks_not_mem m_ii [streamBid] (by simpa using hbm)]
              exact libGlobalsOk_of_blocks_eq (hslot_s.drop_libGlobalsOk hlib0 hlib_ii) hdrop_eq
            vc_unfold_to_loop
            refine ⟨rfl, hlib_ret, dest, .ptr dlb dloff, source, .ptr slb sloff, r_ii, rfl, rfl, heff_ret, ?_, ?_⟩
            · have hsl_eq : (m_ii.freeStack [streamBid]).blocks slb = m.blocks slb := by
                rw [freeStack_blocks_not_mem _ _ (by simpa using hsl_ne_s),
                  heff1_ii.2.2.1 slb (by simp [hsl_blk1]) (touchesBlock_nil _) hsl_ne_s id, hsl_blk1, hsl_blk]
              exact Or.inr ⟨len0, by rw [readU64?_congr_block hsl_eq]; exact hsl_u64⟩
            · have hdl_eq : (m_ii.freeStack [streamBid]).blocks dlb = m.blocks dlb := by
                rw [freeStack_blocks_not_mem _ _ (by simpa using hdl_ne_s),
                  heff1_ii.2.2.1 dlb (by simp [hdl_blk1]) (touchesBlock_nil _) hdl_ne_s id, hdl_blk1, hdl_blk]
              exact Or.inr ⟨left0Bv.toNat, by rw [readU64?_congr_block hdl_eq]; exact hdl_u64⟩
          · -- Success branch: `r_ii = 0`
            intro hr_z
            have hr_eq0 : r_ii = 0 := by simpa using hr_z
            subst hr_eq0
            rcases hii_cases with ⟨_, sb_ii, soff_ii, iw0, hptr_ii, hiw0_win, hiw0_fresh_ver,
              hiw0_ne_s, hiw0_m0, hiw0_err, hiw0_inv, hiw0_acc, hiw0_pres_flds, hiw0_head, _, _, _, _⟩ | ⟨hne0, _⟩
            · injection hptr_ii with hsb_eq hsoff_eq
              subst hsb_eq; subst hsoff_eq
              -- Build `LocalEffect m1 m_ii`
              have heff_ii_clean : LocalEffect m_ver m_ii os os [] (fun b => b = streamBid)
                  (fun b => b = iw0.stBid) (fun _ => False) := by
                refine localEffect_fold_mr heff_ii
                  (fun b _ htm => by have := hmut_ii b htm; simp [PtrBlock] at this; exact this)
                  (fun b _ ha => ?_)
                obtain ⟨_, _, _, sb2, soff2, iw2, hptr2, hinv2, rfl⟩ := halloc_ii b ha
                injection hptr2 with h1 h2; subst h1; subst h2
                exact (inflateStateInv_win_unique hinv2 hiw0_inv).1
              have heff1_ii : LocalEffect m1 m_ii os os [] (fun b => b = streamBid)
                  (fun b => b = iw0.stBid) (fun _ => False) := by
                have htr := heff1_ver.trans heff_ii_clean
                exact htr.mono (fun _ _ h => by simp at h) (fun _ h => by simp at h)
                  (fun b h => by rcases h with h1 | h2 | ⟨_, hf⟩; exact h1; exact h2; exact False.elim hf)
                  (fun b h => by rcases h with ⟨hf, _⟩ | h2; exact False.elim hf; exact h2)
              have hiw0_fresh_m1 : (m1.blocks iw0.stBid).isNone = true := by
                cases hmb : m1.blocks iw0.stBid with
                | none => rfl
                | some blk =>
                  exfalso
                  have hne_st : iw0.stBid ≠ streamBid := hiw0_ne_s
                  have heq := heff1_ver.2.2.1 iw0.stBid (by simp [hmb]) (touchesBlock_nil _) hne_st id
                  rw [hmb] at heq; rw [heq] at hiw0_fresh_ver; cases hiw0_fresh_ver
              have hiw0_fresh_m : (m.blocks iw0.stBid).isNone = true := by
                cases hmb : m.blocks iw0.stBid with
                | none => rfl
                | some blk =>
                  have := hslot_s.blocks_eq_of_some hmb
                  rw [this] at hiw0_fresh_m1; cases hiw0_fresh_m1
              have hstream_stk_ii : ∃ sblk, m_ii.blocks streamBid = some sblk ∧ sblk.kind = .stack := by
                obtain ⟨sblk, hsblk, hsk⟩ := hstream_stk1
                obtain ⟨blk', hb', hmeta, _⟩ := heff1_ii.2.2.2.1 streamBid sblk hsblk (Or.inr rfl) id
                exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
              have htc_ii : TypedCell prog.tags m_ii (.ptr streamBid 0) (.structTy "z_stream_s") := by
                rcases structAt_to_typedCell_zStream hstruct1 with ⟨_, _, sblk, _, hsblk, hsp, hsin, hsal⟩
                obtain ⟨blk', hb', hmeta, _⟩ := heff1_ii.2.2.2.1 streamBid sblk hsblk (Or.inr rfl) id
                refine ⟨streamBid, 0, blk', rfl, hb', hmeta.2.2.1.trans hsp, ?_, ?_⟩
                · unfold Mem.inBounds at hsin ⊢; rw [hmeta.1]; exact hsin
                · unfold Mem.isAligned at hsal ⊢; rw [hmeta.2.2.2.2]; exact hsal
              have hs_ii : StructAt prog.tags m_ii streamBid 0 zStreamSchema true FieldVals.empty :=
                TypedCell.to_structAt_empty (zStreamLayoutOK_of_init h) htc_ii
              have hnext_in_ii : readField? prog.tags m_ii (.ptr streamBid 0) "z_stream_s" "next_in" = some source := by
                rw [hiw0_pres_flds "next_in" (by simp)]
                have hr := hs_ver.readField (fld := "next_in") rfl (by simp [FieldVals.set])
                unfold readField?; dsimp only [bind, Option.bind]
                have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome (f := ⟨"next_in", 0, constBytefPtrTy, 8, 8⟩) (by simp [zStreamSchema])
                simp only [zStreamSchema] at hfl; rw [hfl]; exact hr
              have havail_in_ii : readNatField? prog.tags m_ii (.ptr streamBid 0) "z_stream_s" "avail_in" = some 0 := by
                unfold readNatField?
                rw [hiw0_pres_flds "avail_in" (by simp)]
                have hr := hs_ver.readField (fld := "avail_in") rfl (by simp [FieldVals.set])
                unfold readField?; dsimp only [bind, Option.bind]
                have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome (f := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩) (by simp [zStreamSchema])
                simp only [zStreamSchema] at hfl; rw [hfl, hr]; decide
              obtain ⟨htot_in_ii, htot_out_ii⟩ := inflateAccumulators_totals hiw0_inv hiw0_acc
              -- 10. `stream.next_out = dest; stream.avail_out = 0;`
              vc_unfold_to_loop
              vc_member_write
              vc_unfold_to_loop
              vc_member_write
              vc_unfold_to_loop
              have hdest1_vt : ValScalarTyped bytefPtrTy dest1 := by
                rcases hdest1_ptr with rfl | ⟨db, doff, rfl⟩ <;> simp [ValScalarTyped, CTy.unqual]
              refine ⟨hdest1_vt, fun m7 hmut_no hs7 hno_rd => ?_⟩
              vc_member_write
              vc_unfold_to_loop
              vc_member_write
              vc_unfold_to_loop
              refine ⟨⟨0, rfl⟩, fun m8 hmut_ao hs8 hao_rd => ?_⟩
              -- Preserve properties from m_ii -> m7 -> m8 (wrote bytes [24,32) and [32,36))
              have hs_some_ii : (m_ii.blocks streamBid).isSome = true := by
                rcases hstream_stk_ii with ⟨b, hb, _⟩; simp [hb]
              have hs_some_7 : (m7.blocks streamBid).isSome = true := by
                rcases hs7.cell with ⟨b, hb, _⟩; simp [hb]
              have hstream_stk7 : ∃ sblk, m7.blocks streamBid = some sblk ∧ sblk.kind = .stack := by
                obtain ⟨sblk, hsblk, hsk⟩ := hstream_stk_ii
                obtain ⟨blk', hb', hmeta, _⟩ := hmut_no.2.2 sblk hsblk
                exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
              have hstream_stk8 : ∃ sblk, m8.blocks streamBid = some sblk ∧ sblk.kind = .stack := by
                obtain ⟨sblk, hsblk, hsk⟩ := hstream_stk7
                obtain ⟨blk', hb', hmeta, _⟩ := hmut_ao.2.2 sblk hsblk
                exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
              have hlib8 : LibGlobalsOk prog gEnv m0 os0 m8 os :=
                memMutRange_libGlobalsOk (memMutRange_libGlobalsOk hlib_ii hmut_no hm0_s herr_s) hmut_ao hm0_s herr_s
              have hiw0_not_sb : streamBid ∉ iw0.ownedList := by
                simp [InflateWitness.ownedList, hiw0_win, hiw0_ne_s.symm]
              have hiw0_inv8 : InflateStateInv prog.tags gEnv m8 (.ptr streamBid 0) iw0 :=
                inflateStateInv_of_zStream_low_write h hmut_ao hs_some_7 (by decide) hiw0_not_sb hstream_stk7
                  (inflateStateInv_of_zStream_low_write h hmut_no hs_some_ii (by decide) hiw0_not_sb hstream_stk_ii hiw0_inv)
              have heff1_8 : LocalEffect m1 m8 os os [] (fun b => b = streamBid) (fun b => b = iw0.stBid) (fun _ => False) :=
                (heff1_ii.step_memMutRange_gen hmut_no hs_some_ii (Or.inl rfl)).step_memMutRange_gen
                  hmut_ao hs_some_7 (Or.inl rfl)
              have hnext_in8 : readField? prog.tags m8 (.ptr streamBid 0) "z_stream_s" "next_in" = some source := by
                rw [readField?_zStream_of_memMutRange_disj h hmut_ao hs_some_7 (fld := "next_in") rfl (Or.inl (by decide)),
                  readField?_zStream_of_memMutRange_disj h hmut_no hs_some_ii (fld := "next_in") rfl (Or.inl (by decide)),
                  hnext_in_ii]
              have havail_in8 : readNatField? prog.tags m8 (.ptr streamBid 0) "z_stream_s" "avail_in" = some 0 := by
                rw [readNatField?_zStream_of_memMutRange_disj h hmut_ao hs_some_7 (fld := "avail_in") rfl (Or.inl (by decide)),
                  readNatField?_zStream_of_memMutRange_disj h hmut_no hs_some_ii (fld := "avail_in") rfl (Or.inl (by decide)),
                  havail_in_ii]
              have hnext_out8 : readField? prog.tags m8 (.ptr streamBid 0) "z_stream_s" "next_out" = some dest1 := by
                rw [readField?_zStream_of_memMutRange_disj h hmut_ao hs_some_7 (fld := "next_out") rfl (Or.inl (by decide))]
                unfold readField?; dsimp only [bind, Option.bind]
                have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome (f := ⟨"next_out", 24, bytefPtrTy, 8, 8⟩) (by simp [zStreamSchema])
                simp only [zStreamSchema] at hfl; rw [hfl]; exact hno_rd
              have havail_out8 : readNatField? prog.tags m8 (.ptr streamBid 0) "z_stream_s" "avail_out" = some 0 := by
                unfold readNatField? readField?; dsimp only [bind, Option.bind]
                have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome (f := ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩) (by simp [zStreamSchema])
                simp only [zStreamSchema] at hfl; rw [hfl, hao_rd]; decide
              have htot_in8 : ∃ ti, readNatField? prog.tags m8 (.ptr streamBid 0) "z_stream_s" "total_in" = some ti := by
                rcases htot_in_ii with ⟨ti, hti⟩
                exact ⟨ti, by
                  rw [readNatField?_zStream_of_memMutRange_disj h hmut_ao hs_some_7 (fld := "total_in") rfl (Or.inl (by decide)),
                    readNatField?_zStream_of_memMutRange_disj h hmut_no hs_some_ii (fld := "total_in") rfl (Or.inl (by decide)),
                    hti]⟩
              have htot_out8 : ∃ to_, readNatField? prog.tags m8 (.ptr streamBid 0) "z_stream_s" "total_out" = some to_ := by
                rcases htot_out_ii with ⟨to_, hto⟩
                exact ⟨to_, by
                  rw [readNatField?_zStream_of_memMutRange_disj h hmut_ao hs_some_7 (fld := "total_out") rfl (Or.inr (by decide)),
                    readNatField?_zStream_of_memMutRange_disj h hmut_no hs_some_ii (fld := "total_out") rfl (Or.inr (by decide)),
                    hto]⟩
              have hhead8 : readField? prog.tags m8 (.ptr iw0.stBid 0) "inflate_state" "head" = some .null := by
                rw [readField?_congr_block prog.tags (hmut_ao.2.1 iw0.stBid hiw0_ne_s),
                  readField?_congr_block prog.tags (hmut_no.2.1 iw0.stBid hiw0_ne_s), hiw0_head]
              obtain ⟨ai0Bv, hai0_nat, hai0_rv⟩ := readVal_u32_of_readNatField?_zStream h (fld := "avail_in") rfl rfl havail_in8
              have hai0_eq0 : ai0Bv = 0 := BitVec.eq_of_toNat_eq (by simpa using hai0_nat)
              subst hai0_eq0
              have hs8_avails : StructAt prog.tags m8 streamBid 0 zStreamSchema true
                  ((FieldVals.empty.set "avail_in" (.int .u32 0)).set "avail_out" (.int .u32 0)) :=
                structAt_zStream_with_avails h (structAt_to_typedCell_zStream hs8) hai0_rv hao_rd
              -- 11. `do { ... } while (err == Z_OK);`
              apply vcStmtGen_doWhileLoop_intro
              · -- Loop invariant initialization at `s0`
                have hmeas0 : uncompress2ZMeas prog.tags
                    { regs := [("left", .int .u64 left0Bv, zSizeTTy), ("len", .int .u64 len0Bv, zSizeTTy),
                        ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                        ("err", .int .i32 0, .int .i32),
                        ("sourceLen", .ptr slb sloff, zSizeTPtrTy), ("source", source, constBytefPtrTy),
                        ("destLen", .ptr dlb dloff, zSizeTPtrTy), ("dest", dest1, bytefPtrTy)],
                      stack := [("stream", streamBid, zStreamTypedefTy)], mem := m8, os := os } =
                    len0Bv.toNat + (0 : BitVec IntKind.u32.bits).toNat + left0Bv.toNat + (0 : BitVec IntKind.u32.bits).toNat :=
                  uncompress2ZMeas_eq rfl rfl havail_in8 havail_out8
                refine ⟨streamBid, iw0, iw0, dest1, source, .ptr dlb dloff, .ptr slb sloff,
                  len0Bv, left0Bv, len0Bv, left0Bv, 0, source, dest1, 0, 0,
                  rfl, rfl, rfl, rfl, rfl, hmeas0, hlib8, hstream_stk8, hs8_avails, hm0_s, herr_s,
                  hiw0_inv8, hiw0_win, hiw0_not_sb,
                  (fun b hb => by simp [InflateWitness.ownedList, hiw0_win] at hb; subst b; exact ⟨hiw0_m0, hiw0_err⟩),
                  hiw0_inv8, rfl, Or.inl hiw0_win, htot_in8, htot_out8, hhead8,
                  hnext_in8, havail_in8, hnext_out8, havail_out8,
                  by simp, by simp, ?_, fun _ => hiw0_win, ?_,
                  (LocalEffect.refl m8 os).mono (fun _ _ h => h) (fun _ h => h) (fun _ h => False.elim h) (fun _ h => False.elim h)⟩
                · intro hlen_pos
                  rcases hsrc_guard with h0 | ⟨srcB, srcOff, hsrc_eq, hrd_m⟩
                  · exfalso; omega
                  rcases hrd_m with ⟨_, _, srcBlk, hpeq, hsrc_blk, hsrc_in, hsrc_bytes⟩
                  rw [hsrc_eq] at hpeq; cases hpeq
                  have hsrc_ne_s : srcB ≠ streamBid :=
                    Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hsrc_blk) hle_s)
                  have hsrc_ne_st : srcB ≠ iw0.stBid := by
                    intro heq; subst heq; rw [hsrc_blk] at hiw0_fresh_m; cases hiw0_fresh_m
                  have hsrc_blk8 : m8.blocks srcB = some srcBlk := by
                    have h1 := hslot_s.blocks_eq_of_some hsrc_blk
                    rw [heff1_8.2.2.1 srcB (by simp [h1]) (touchesBlock_nil _) hsrc_ne_s id, h1]
                  have h0_off : Int64.ofInt (srcOff.toInt + (len0Bv.toNat - (len0Bv.toNat + (0 : BitVec IntKind.u32.bits).toNat))) = srcOff := by
                    simp
                  refine ⟨srcB, srcOff, hsrc_eq, by rw [h0_off, hsrc_eq],
                    ⟨srcB, srcOff, srcBlk, hsrc_eq, hsrc_blk8, by simpa using hsrc_in, by simpa using hsrc_bytes⟩,
                    hsrc_ne_s, hsrc_ne_st, fun wb hwb => by rw [hiw0_win] at hwb; cases hwb, ?_⟩
                  intro hleft_pos
                  rw [hdest1_eq hleft_pos]
                  intro hpb
                  cases dest with
                  | ptr db doff =>
                    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
                    exact hdj_d_s srcB doff srcOff rfl hsrc_eq rfl
                  | _ => simp [PtrBlock] at hpb
                · intro hleft_pos
                  rcases hdst_guard with h0 | ⟨dstB, dstOff, hdst_eq, hwr_m⟩
                  · exfalso; omega
                  rcases hwr_m with ⟨_, _, dstBlk, hpeq, hdst_blk, hdst_p, hdst_in⟩
                  rw [hdst_eq] at hpeq; cases hpeq
                  have hdst_ne_s : dstB ≠ streamBid :=
                    Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdst_blk) hle_s)
                  have hdst_ne_st : dstB ≠ iw0.stBid := by
                    intro heq; subst heq; rw [hdst_blk] at hiw0_fresh_m; cases hiw0_fresh_m
                  have hdst_blk8 : m8.blocks dstB = some dstBlk := by
                    have h1 := hslot_s.blocks_eq_of_some hdst_blk
                    rw [heff1_8.2.2.1 dstB (by simp [h1]) (touchesBlock_nil _) hdst_ne_s id, h1]
                  have h0_off : Int64.ofInt (dstOff.toInt + (left0Bv.toNat - (left0Bv.toNat + (0 : BitVec IntKind.u32.bits).toNat))) = dstOff := by
                    simp
                  refine ⟨dstB, dstOff, by rw [hdest1_eq hleft_pos, hdst_eq], by rw [h0_off, hdest1_eq hleft_pos, hdst_eq],
                    ⟨dstB, dstOff, dstBlk, by rw [hdest1_eq hleft_pos, hdst_eq], hdst_blk8, hdst_p, by simpa using hdst_in⟩,
                    hdst_ne_s, hdst_ne_st, fun wb hwb => by rw [hiw0_win] at hwb; cases hwb⟩
              · -- Loop step: from `uncompress2ZLoopInv`
                intro n_loop s1 hinv1
                rcases hinv1 with ⟨streamBid', iw0', iw, dest1', source', destLen', sourceLen',
                  len0Bv', left0Bv', lenBv, leftBv, errBv, nextIn, nextOut, availInBv, availOutBv,
                  hs0_stk, hs1_stk, hs0_regs, hs1_regs, hs1_os, hn_eq, hlib_s1, hstream_stk_s1,
                  hs_s1, _, _, hiw0'_inv, hiw0'_win, _, _, hiw_inv, hiw_st_eq, hiw_win_cases,
                  htot_in_s1, htot_out_s1, hhead_s1, hnext_in_s1, havail_in_s1, hnext_out_s1, havail_out_s1,
                  hlen_le, hleft_le, hsrc_inv_s1, hleft0_win, hdst_inv_s1, heff_s0_s1⟩
                -- Unify `s0` components!
                simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hs0_stk hs0_regs
                rcases hs0_stk with rfl
                rcases hs0_regs with ⟨h_l0, h_n0, _, _, h_sl, h_src, h_dl, h_d1⟩
                injection h_l0 with h_l0'; subst h_l0'
                injection h_n0 with h_n0'; subst h_n0'
                subst h_sl; subst h_src; subst h_dl; subst h_d1
                have hiw0_eq := inflateStateInv_win_unique hiw0'_inv hiw0_inv8
                have hiw_st : iw.stBid = iw0.stBid := hiw_st_eq.trans hiw0_eq.1
                rcases s1 with ⟨regs1, stk1, mem1, os1⟩
                dsimp only at hs1_stk hs1_regs hs1_os hn_eq hlib_s1 hstream_stk_s1 hs_s1
                dsimp only at hiw_inv htot_in_s1 htot_out_s1 hhead_s1 hnext_in_s1 havail_in_s1 hnext_out_s1
                dsimp only at havail_out_s1 hsrc_inv_s1 hdst_inv_s1 heff_s0_s1
                subst hs1_stk; subst hs1_regs; subst hs1_os
                have hiw_not_sb : streamBid ∉ iw.ownedList := by
                  simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
                  rintro (h1 | h2)
                  · rw [hiw_st] at h1; exact hiw0_ne_s h1.symm
                  · rcases hiw_win_cases with hnone | ⟨wb, hwb, _, hwb_ne_s, _, _, _⟩
                    · rw [hnone] at h2; cases h2
                    · rw [hwb] at h2; simp at h2; exact hwb_ne_s h2.symm
                have hiw_fresh_lib : HeapBlocksFreshFromLib m0 os0 iw.ownedList := by
                  intro b hb
                  simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl | h2
                  · rw [hiw_st]; exact ⟨hiw0_m0, hiw0_err⟩
                  · rcases hiw_win_cases with hnone | ⟨wb, hwb, _, _, hwb_m0, hwb_err, _⟩
                    · rw [hnone] at h2; cases h2
                    · rw [hwb] at h2; simp at h2; subst h2; exact ⟨hwb_m0, hwb_err⟩
                -- Now define continuation AFTER `if (stream.avail_out == 0)` and AFTER `if (stream.avail_in == 0)`
                have hafter_in : ∀ (mem_i : Mem) (lenBv_i leftBv_i : BitVec IntKind.u64.bits)
                    (availInBv_i availOutBv_i : BitVec IntKind.u32.bits),
                    lenBv_i.toNat + availInBv_i.toNat = lenBv.toNat + availInBv.toNat →
                    leftBv_i.toNat + availOutBv_i.toNat = leftBv.toNat + availOutBv.toNat →
                    LibGlobalsOk prog gEnv m0 os0 mem_i os →
                    (∃ sblk, mem_i.blocks streamBid = some sblk ∧ sblk.kind = .stack) →
                    StructAt prog.tags mem_i streamBid 0 zStreamSchema true
                      ((FieldVals.empty.set "avail_in" (.int .u32 availInBv_i)).set "avail_out" (.int .u32 availOutBv_i)) →
                    InflateStateInv prog.tags gEnv mem_i (.ptr streamBid 0) iw →
                    (∃ ti, readNatField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "total_in" = some ti) →
                    (∃ to_, readNatField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "total_out" = some to_) →
                    readField? prog.tags mem_i (.ptr iw.stBid 0) "inflate_state" "head" = some .null →
                    readField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "next_in" = some nextIn →
                    readNatField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "avail_in" = some availInBv_i.toNat →
                    readField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "next_out" = some nextOut →
                    readNatField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "avail_out" = some availOutBv_i.toNat →
                    (∀ b, b ≠ streamBid → mem_i.blocks b = mem1.blocks b) →
                    LocalEffect m8 mem_i os os []
                      (fun b => b = streamBid ∨ b = iw0.stBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest1 = some b))
                      (fun b => iw.win? = some b) (fun _ => False) →
                    vcStmtGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                      prog.globalEnv (.int .i32)
                      { normal := fun s2 => vcExprR prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                          prog.globalEnv s2 [] [] (.binary .eq (.var "err") (.lit 0))
                          (fun vc _ s3 _ _ => vcBranch vc
                            (uncompress2ZMeas prog.tags s3 < n_loop ∧
                              uncompress2ZLoopInv prog gEnv m0 os0
                                { regs := [("left", .int .u64 left0Bv, zSizeTTy), ("len", .int .u64 len0Bv, zSizeTTy),
                                    ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                                    ("err", .int .i32 0, .int .i32),
                                    ("sourceLen", .ptr slb sloff, zSizeTPtrTy), ("source", source, constBytefPtrTy),
                                    ("destLen", .ptr dlb dloff, zSizeTPtrTy), ("dest", dest1, bytefPtrTy)],
                                  stack := [("stream", streamBid, zStreamTypedefTy)], mem := m8, os := os }
                                (uncompress2ZMeas prog.tags s3) s3)
                            (vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                              prog.globalEnv (.int .i32)
                              { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                                  [dest, .ptr dlb dloff, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
                                onBreak := fun _ => False
                                onContinue := fun _ => False
                                onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                                  [dest, .ptr dlb dloff, source, .ptr slb sloff] rv m' os'
                                onGoto := fun _ _ => False }
                              s3
                              (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
                               | .block (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest) => rest
                               | _ => [])))
                        onBreak := fun _ => False
                        onContinue := fun _ => False
                        onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, .ptr dlb dloff, source, .ptr slb sloff] rv m' os'
                        onGoto := fun _ _ => False }
                      { regs := [("left", .int .u64 leftBv_i, zSizeTTy), ("len", .int .u64 lenBv_i, zSizeTTy),
                          ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                          ("err", .int .i32 errBv, .int .i32),
                          ("sourceLen", .ptr slb sloff, zSizeTPtrTy), ("source", source, constBytefPtrTy),
                          ("destLen", .ptr dlb dloff, zSizeTPtrTy), ("dest", dest1, bytefPtrTy)],
                        stack := [("stream", streamBid, zStreamTypedefTy)], mem := mem_i, os := os }
                      (.expr (.assign .eq (.var "err") (.call (.var "inflate") [.addrOf (.var "stream"), .lit 0]))) := by
                  intro mem_i lenBv_i leftBv_i availInBv_i availOutBv_i hsum_in hsum_out
                    hlib_i hstk_i hs_i hiw_inv_i htot_in_i htot_out_i hhead_i
                    hnext_in_i havail_in_i hnext_out_i havail_out_i hmem_i_other heff_8_i
                  vc_unfold_to_loop
                  have hgl_inf : prog.globalEnv.lookup "inflate" = none := by
                    rw [h.globalEnv_eq]; exact h.base.gEnv_lookup_none "inflate" (by decide)
                  have hen_inf : Sem.enumConst? prog.tags "inflate" = none := by
                    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
                  rw [hgl_inf, hen_inf, h.prog_fnProtos_inflate]
                  vc_unfold_to_loop
                  have hspec_inf : (uncompress2ZSpecs hi).toContracts "inflate" = some hi.inflate.spec.toContract := by
                    simp [uncompress2ZSpecs, SpecEnv.toContracts, hi.inflateEnd.sym_eq, hi.inflate.sym_eq,
                      Zlib.Inflate.inflateTU_fn_inflateEnd, Zlib.Inflate.inflateTU_fn_inflate]
                  rw [hspec_inf]
                  refine ⟨by rw [hi.inflate.variadic_eq]; rfl,
                    by rw [hi.inflate.retTy_eq]; rfl,
                    by rw [hi.inflate.paramTys_eq]; rfl,
                    rfl, ?_⟩
                  vc_unfold_to_loop
                  have hco_inf : Sem.coerceCallArgs mem_i hi.inflate.spec.paramTys hi.inflate.spec.variadic
                      [(.ptr streamBid 0, .ptr zStreamTypedefTy), (.int .i32 0, .int .i32)] =
                      some [.ptr streamBid 0, .int .i32 0] := by
                    rw [hi.inflate.paramTys_eq, hi.inflate.variadic_eq]
                    exact coerceCallArgs_inflate
                  rw [hco_inf]
                  dsimp only
                  refine ⟨?_, ?_⟩
                  · -- Precondition `InflatePre`
                    rw [hi.inflate.pre_eq]
                    refine ⟨hlib_i, .ptr streamBid 0, 0, rfl, Or.inr ⟨streamBid, 0, iw, nextIn, nextOut,
                      availInBv_i.toNat, availOutBv_i.toNat, rfl, structAt_to_typedCell_zStream hs_i,
                      hiw_inv_i, htot_in_i, htot_out_i, hiw_not_sb, hiw_fresh_lib, hm0_s, herr_s,
                      hnext_in_i, havail_in_i, hnext_out_i, havail_out_i, ?_, ?_, ?_, ?_,
                      fun hd hhd => by rw [hhead_i] at hhd; exact (Option.some.inj hhd).symm⟩⟩
                    · -- Readable nextIn
                      by_cases h0 : availInBv_i.toNat = 0
                      · exact Or.inl h0
                      · right
                        have hlen0_pos : len0Bv.toNat > 0 := by omega
                        obtain ⟨srcB, srcOff, hsrc_eq, hni_eq, hrd_s1, hsrc_ne_s, hsrc_ne_st, hsrc_ne_w, _⟩ :=
                          hsrc_inv_s1 hlen0_pos
                        have hrd_i : Readable mem_i nextIn availInBv_i.toNat := by
                          rw [hni_eq] at hrd_s1 ⊢
                          exact readable_mono_len (readable_of_blocks_eq hrd_s1 (hmem_i_other srcB hsrc_ne_s)) (by omega)
                        refine ⟨hrd_i, ?_⟩
                        rw [hni_eq]
                        simp only [DisjointFrom, PtrBlock]
                        rintro (hmem_o | rfl)
                        · simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem_o
                          rcases hmem_o with h1 | h2
                          · rw [hiw_st] at h1; exact hsrc_ne_st h1
                          · cases hw : iw.win? with
                            | none => rw [hw] at h2; cases h2
                            | some wb => rw [hw] at h2; simp at h2; exact hsrc_ne_w wb hw h2
                        · exact hsrc_ne_s rfl
                    · -- Writable nextOut
                      by_cases h0 : availOutBv_i.toNat = 0
                      · exact Or.inl h0
                      · right
                        have hleft0_pos : left0Bv.toNat > 0 := by omega
                        obtain ⟨dstB, dstOff, hdst_eq, hno_eq, hwr_s1, hdst_ne_s, hdst_ne_st, hdst_ne_w⟩ :=
                          hdst_inv_s1 hleft0_pos
                        have hwr_i : Writable mem_i nextOut availOutBv_i.toNat := by
                          rw [hno_eq] at hwr_s1 ⊢
                          exact writable_mono_len (writable_of_blockMetaEq hwr_s1
                            (fun blk hb => ⟨blk, (hmem_i_other dstB hdst_ne_s).trans hb, BlockMetaEq.refl blk⟩)) (by omega)
                        refine ⟨hwr_i, ?_⟩
                        rw [hno_eq]
                        simp only [DisjointFrom, PtrBlock]
                        rintro (hmem_o | rfl)
                        · simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem_o
                          rcases hmem_o with h1 | h2
                          · rw [hiw_st] at h1; exact hdst_ne_st h1
                          · cases hw : iw.win? with
                            | none => rw [hw] at h2; cases h2
                            | some wb => rw [hw] at h2; simp at h2; exact hdst_ne_w wb hw h2
                        · exact hdst_ne_s rfl
                    · -- PtrBlock nextIn ≠ PtrBlock nextOut
                      by_cases h1 : availInBv_i.toNat = 0
                      · exact Or.inl h1
                      · by_cases h2 : availOutBv_i.toNat = 0
                        · exact Or.inr (Or.inl h2)
                        · right; right
                          obtain ⟨srcB, srcOff, _, hni_eq, _, _, _, _, hsrc_ne_d⟩ := hsrc_inv_s1 (by omega)
                          obtain ⟨dstB, dstOff, hdst_eq, hno_eq, _, _, _, _⟩ := hdst_inv_s1 (by omega)
                          rw [hni_eq, hno_eq]; simp only [PtrBlock, ne_eq, Option.some.injEq]
                          intro heq; subst heq
                          exact hsrc_ne_d (by omega) (by rw [hdst_eq]; rfl)
                    · -- availOut = 0 → wsize = 0 ∨ Readable mem_i nextOut 0
                      intro h0 ws hws
                      by_cases hleft0_z : left0Bv.toNat = 0
                      · exact Or.inl (inflateStateInv_wsize_zero_of_win_none hiw_inv_i (hleft0_win hleft0_z) hws)
                      · right
                        obtain ⟨dstB, dstOff, _, hno_eq, hwr_s1, hdst_ne_s, _, _⟩ := hdst_inv_s1 (by omega)
                        rw [hno_eq] at hwr_s1 ⊢
                        exact writable_zero_to_readable (writable_mono_len
                          (writable_of_blockMetaEq hwr_s1
                            (fun blk hb => ⟨blk, (hmem_i_other dstB hdst_ne_s).trans hb, BlockMetaEq.refl blk⟩))
                          (Nat.zero_le _))
                  · -- Postcondition `FrozenInflatePost`
                    intro rv_inf m_inf os_inf hpost_inf
                    rw [hi.inflate.post_eq] at hpost_inf
                    rcases hpost_inf with ⟨⟨hos_inf, hlib_inf, strmP, flP, r_inf, hargs_inf, hret_inf, hinf_cases⟩,
                      strmP2, mr_inf, mb_inf, alloc_inf, hhd_inf, heff_inf, _, hinf_eff_props⟩
                    injection hargs_inf with hs_eq _; subst hs_eq; subst hos_inf; subst hret_inf
                    simp only [List.head?_cons, Option.some.injEq] at hhd_inf; subst hhd_inf
                    rcases hinf_cases with ⟨hbad, _⟩ | ⟨sb_inf, soff_inf, iw_old, iw', nextIn_old, nextIn',
                      nextOut_old, nextOut', availIn_old, availIn', availOut_old, availOut',
                      hptr_inf, hiw_old_inv, hiw'_inv, hiw'_acc, _, hhead_inf, hiw'_st_old, hiw'_win_cases,
                      hni_old, hai_old, hno_old, hao_old, hni', hai', hno', hao',
                      hai_le, hao_le, hai_eq_imp, hai_lt_imp, hao_eq_imp, hao_lt_imp,
                      hprog, _, _, _, _, _⟩
                    · cases hbad
                    injection hptr_inf with h1 h2; subst h1; subst h2
                    have hiw_eq_old := inflateStateInv_win_unique hiw_old_inv hiw_inv_i
                    have hiw'_st : iw'.stBid = iw0.stBid := (hiw'_st_old.trans hiw_eq_old.1).trans hiw_st
                    rw [hni_old] at hnext_in_i; injection hnext_in_i with hni_eq_old; subst hni_eq_old
                    rw [hai_old] at havail_in_i; injection havail_in_i with hai_eq_old; subst hai_eq_old
                    rw [hno_old] at hnext_out_i; injection hnext_out_i with hno_eq_old; subst hno_eq_old
                    rw [hao_old] at havail_out_i; injection havail_out_i with hao_eq_old; subst hao_eq_old
                    obtain ⟨hmut_inf, halloc_inf⟩ := hinf_eff_props streamBid 0 iw nextOut availOutBv_i.toNat availOut'
                      rfl hiw_inv_i hno_old hao_old hao'
                    -- Derive iw'.win? properties
                    have hiw'_win_props : iw'.win? = none ∨
                        ∃ wb, iw'.win? = some wb ∧ (m8.blocks wb).isNone = true ∧ wb ≠ streamBid ∧
                          (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ≠ iw0.stBid := by
                      rcases hiw'_win_cases with heq_w | ⟨_, _, wb, hwb, hwb_fresh_i, hwb_ne_s, hwb_m0, hwb_err, hwb_not_old⟩
                      · rw [heq_w, hiw_eq_old.2]; exact hiw_win_cases
                      · right
                        have hwb_fresh_8 : (m8.blocks wb).isNone = true :=
                          localEffect_none_of_post_none heff_8_i hwb_fresh_i
                        have hwb_ne_st : wb ≠ iw0.stBid := by
                          intro heq; apply hwb_not_old
                          simp [InflateWitness.ownedList, hiw_eq_old.1, hiw_st, heq]
                        exact ⟨wb, hwb, hwb_fresh_8, hwb_ne_s, hwb_m0, hwb_err, hwb_ne_st⟩
                    -- Compose `LocalEffect m8 m_inf`
                    have heff_inf_clean : LocalEffect mem_i m_inf os os []
                        (fun b => b = streamBid ∨ b ∈ iw.ownedList ∨
                          (left0Bv.toNat > 0 ∧ PtrBlock dest1 = some b))
                        (fun b => iw'.win? = some b) (fun _ => False) := by
                      refine localEffect_fold_mr heff_inf (fun b _ htm => ?_) (fun b _ ha => ?_)
                      · rcases hmut_inf b htm with rfl | hmem_o | ⟨hlt_o, hpb_no⟩
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl hmem_o)
                        · right; right
                          have hleft0_pos : left0Bv.toNat > 0 := by omega
                          obtain ⟨dstB, dstOff, hdst_eq, hno_eq, _, _, _, _⟩ := hdst_inv_s1 hleft0_pos
                          rw [hno_eq] at hpb_no
                          exact ⟨hleft0_pos, by rw [hdst_eq]; exact hpb_no⟩
                      · obtain ⟨_, _, _, _, _, iw2, hinv2, hwin2⟩ := halloc_inf b ha
                        have hu := inflateStateInv_win_unique hinv2 hiw'_inv
                        rw [← hu.2]; exact hwin2
                    have heff_8_inf : LocalEffect m8 m_inf os os []
                        (fun b => b = streamBid ∨ b = iw0.stBid ∨
                          (left0Bv.toNat > 0 ∧ PtrBlock dest1 = some b))
                        (fun b => iw'.win? = some b) (fun _ => False) := by
                      have htr := heff_8_i.trans heff_inf_clean
                      refine localEffect_fold_mr htr (fun b hs8 htm => ?_) (fun b _ ha => ?_)
                      · rcases htm with htr_nil | (h1 | h2 | ⟨hn8, _⟩)
                        · exact False.elim (by rw [touchesBlock_append] at htr_nil; rcases htr_nil with h | h <;> exact touchesBlock_nil _ h)
                        · exact h1
                        · rcases h2 with rfl | hmem_o | hdst_b
                          · exact Or.inl rfl
                          · simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem_o
                            rcases hmem_o with rfl | hw_mem
                            · exact Or.inr (Or.inl hiw_st)
                            · exfalso
                              rcases hiw_win_cases with hnone | ⟨wb, hwb, hwb_n8, _, _, _, _⟩
                              · rw [hnone] at hw_mem; cases hw_mem
                              · rw [hwb] at hw_mem; simp at hw_mem; subst hw_mem
                                cases hm8b : m8.blocks wb <;> simp [hm8b] at hs8 hwb_n8
                          · exact Or.inr (Or.inr hdst_b)
                        · cases hm8b : m8.blocks b <;> simp [hm8b] at hs8 hn8
                      · rcases ha with ⟨hw_old, _⟩ | hw_new
                        · rcases hiw'_win_cases with heq_w | ⟨_, hiw_old_none, _⟩
                          · rw [heq_w, hiw_eq_old.2]; exact hw_old
                          · rw [hiw_eq_old.2] at hiw_old_none; rw [hiw_old_none] at hw_old; cases hw_old
                        · exact hw_new
                    obtain ⟨availInBv', hai'_nat, hai'_rv⟩ := readVal_u32_of_readNatField?_zStream h (fld := "avail_in") rfl rfl hai'
                    obtain ⟨availOutBv', hao'_nat, hao'_rv⟩ := readVal_u32_of_readNatField?_zStream h (fld := "avail_out") rfl rfl hao'
                    have htc_inf : TypedCell prog.tags m_inf (.ptr streamBid 0) (.structTy "z_stream_s") := by
                      rcases structAt_to_typedCell_zStream hs_i with ⟨_, _, sblk, _, hsblk, hsp, hsin, hsal⟩
                      obtain ⟨blk', hb', hmeta, _⟩ := heff_inf_clean.2.2.2.1 streamBid sblk hsblk (Or.inr (Or.inl rfl)) id
                      refine ⟨streamBid, 0, blk', rfl, hb', hmeta.2.2.1.trans hsp, ?_, ?_⟩
                      · unfold Mem.inBounds at hsin ⊢; rw [hmeta.1]; exact hsin
                      · unfold Mem.isAligned at hsal ⊢; rw [hmeta.2.2.2.2]; exact hsal
                    have hs_inf : StructAt prog.tags m_inf streamBid 0 zStreamSchema true
                        ((FieldVals.empty.set "avail_in" (.int .u32 availInBv')).set "avail_out" (.int .u32 availOutBv')) :=
                      structAt_zStream_with_avails h htc_inf hai'_rv hao'_rv
                    have hstk_inf : ∃ sblk, m_inf.blocks streamBid = some sblk ∧ sblk.kind = .stack := by
                      obtain ⟨sblk, hsblk, hsk⟩ := hstk_i
                      obtain ⟨blk', hb', hmeta, _⟩ := heff_inf_clean.2.2.2.1 streamBid sblk hsblk (Or.inr (Or.inl rfl)) id
                      exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
                    obtain ⟨htot_in_inf, htot_out_inf⟩ := inflateAccumulators_totals hiw'_inv hiw'_acc
                    -- `err = r_inf;` then `while (err == 0)`
                    vc_unfold_to_loop
                    vc_bind
                    vc_unfold_to_loop
                    vc_branch
                    · -- Loop continues (`r_inf = 0`)
                      intro hr_eq0_raw
                      have hr_eq0 : r_inf = 0 := by simpa using hr_eq0_raw
                      have hr_toInt0 : r_inf.toInt = 0 := by rw [hr_eq0]; decide
                      have hstrict := hprog hr_toInt0
                      have hmeas_next : uncompress2ZMeas prog.tags
                          { regs := [("left", .int .u64 leftBv_i, zSizeTTy), ("len", .int .u64 lenBv_i, zSizeTTy),
                              ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                              ("err", .int .i32 r_inf, .int .i32),
                              ("sourceLen", .ptr slb sloff, zSizeTPtrTy), ("source", source, constBytefPtrTy),
                              ("destLen", .ptr dlb dloff, zSizeTPtrTy), ("dest", dest1, bytefPtrTy)],
                            stack := [("stream", streamBid, zStreamTypedefTy)], mem := m_inf, os := os } =
                          lenBv_i.toNat + availInBv'.toNat + leftBv_i.toNat + availOutBv'.toNat :=
                        uncompress2ZMeas_eq rfl rfl (hai'_nat ▸ hai') (hao'_nat ▸ hao')
                      refine ⟨by rw [hmeas_next]; omega, ?_⟩
                      refine ⟨streamBid, iw0, iw', dest1, source, .ptr dlb dloff, .ptr slb sloff,
                        len0Bv, left0Bv, lenBv_i, leftBv_i, r_inf, nextIn', nextOut', availInBv', availOutBv',
                        rfl, rfl, rfl, rfl, rfl, hmeas_next, hlib_inf, hstk_inf, hs_inf, hm0_s, herr_s,
                        hiw0_inv8, hiw0_win, hiw0_not_sb,
                        (fun b hb => by simp [InflateWitness.ownedList, hiw0_win] at hb; subst b; exact ⟨hiw0_m0, hiw0_err⟩),
                        hiw'_inv, hiw'_st, hiw'_win_props, htot_in_inf, htot_out_inf, hhead_inf,
                        hni', hai'_nat ▸ hai', hno', hao'_nat ▸ hao',
                        by omega, by omega, ?_, ?_, ?_, heff_8_inf⟩
                      · -- Source invariant after `inflate`
                        intro hlen0_pos
                        obtain ⟨srcB, srcOff, hsrc_eq, hni_eq_s1, hrd_s1, hsrc_ne_s, hsrc_ne_st, hsrc_ne_w, hsrc_ne_d⟩ :=
                          hsrc_inv_s1 hlen0_pos
                        have hsrc_not_iw : srcB ∉ iw.ownedList := by
                          simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
                          rintro (h1 | h2)
                          · rw [hiw_st] at h1; exact hsrc_ne_st h1
                          · cases hw : iw.win? with
                            | none => rw [hw] at h2; cases h2
                            | some wb => rw [hw] at h2; simp at h2; exact hsrc_ne_w wb hw h2
                        have hsrc_blk_s1 : ∃ sblk, mem1.blocks srcB = some sblk := by
                          rcases hrd_s1 with ⟨_, _, sblk, hpeq, hsb, _, _⟩
                          rw [hni_eq_s1] at hpeq; injection hpeq with hb _; subst hb; exact ⟨sblk, hsb⟩
                        have hsrc_blk_i : mem_i.blocks srcB = mem1.blocks srcB := hmem_i_other srcB hsrc_ne_s
                        have hsrc_blk_inf : m_inf.blocks srcB = mem_i.blocks srcB := by
                          obtain ⟨sblk, hsb1⟩ := hsrc_blk_s1
                          refine heff_inf_clean.2.2.1 srcB (by rw [hsrc_blk_i, hsb1]; rfl) (touchesBlock_nil _) ?_ id
                          rintro (rfl | hmem_o | ⟨hleft_p, hpb_d⟩)
                          · exact hsrc_ne_s rfl
                          · exact hsrc_not_iw hmem_o
                          · exact hsrc_ne_d hleft_p hpb_d
                        have hsrc_ne_w' : ∀ wb, iw'.win? = some wb → srcB ≠ wb := by
                          intro wb hwb heq; subst heq
                          rcases hiw'_win_props with hnone | ⟨wb2, hwb2, hwb2_n8, _, _, _, _⟩
                          · rw [hnone] at hwb; cases hwb
                          · rw [hwb] at hwb2; injection hwb2 with hweq; subst hweq
                            obtain ⟨sblk, hsb1⟩ := hsrc_blk_s1
                            have hs8 := localEffect_none_of_post_none heff_s0_s1 (b := srcB)
                            have hne_none : (mem1.blocks srcB).isNone = false := by simp [hsb1]
                            cases hm8s : m8.blocks srcB with
                            | some _ => rw [hm8s] at hwb2_n8; cases hwb2_n8
                            | none =>
                              -- srcB existed in mem_i, so cannot be freshly allocated in m_inf
                              rcases hiw'_win_cases with heq_w | ⟨_, _, wb3, hwb3, hwb3_fresh_i, _, _, _, _⟩
                              · rw [heq_w, hiw_eq_old.2] at hwb; exact hsrc_ne_w srcB hwb rfl
                              · rw [hwb] at hwb3; injection hwb3 with hweq3; subst hweq3
                                rw [hsrc_blk_i, hsb1] at hwb3_fresh_i; cases hwb3_fresh_i
                        by_cases heq_ai : availIn' = availInBv_i.toNat
                        · have hni'_eq := hai_eq_imp heq_ai
                          have hrd_inf : Readable m_inf nextIn' (lenBv_i.toNat + availInBv'.toNat) := by
                            rw [hni'_eq, hni_eq_s1] at hrd_s1 ⊢
                            have hlen_eq : lenBv_i.toNat + availInBv'.toNat = lenBv.toNat + availInBv.toNat := by omega
                            rw [hlen_eq]
                            exact readable_of_blocks_eq hrd_s1 (hsrc_blk_inf.trans hsrc_blk_i)
                          refine ⟨srcB, srcOff, hsrc_eq, ?_, hrd_inf, hsrc_ne_s, hsrc_ne_st, hsrc_ne_w', hsrc_ne_d⟩
                          rw [hni'_eq, hni_eq_s1]; congr 2; omega
                        · have hlt_ai : availIn' < availInBv_i.toNat := by omega
                          obtain ⟨ib, ioff, hni_ib, hni'_adv, _⟩ := hai_lt_imp hlt_ai
                          rw [hni_eq_s1] at hni_ib; injection hni_ib with hib hioff; subst hib; subst hioff
                          have hrd_i_full : Readable m_inf nextIn (lenBv_i.toNat + availInBv_i.toNat) := by
                            rw [hni_eq_s1] at hrd_s1 ⊢
                            rw [hsum_in]
                            exact readable_of_blocks_eq hrd_s1 (hsrc_blk_inf.trans hsrc_blk_i)
                          have hsz_src : ∃ srcBlk, m_inf.blocks srcB = some srcBlk ∧
                              0 ≤ srcOff.toInt ∧ srcOff.toInt + (len0Bv.toNat : Int) < 2 ^ 63 := by
                            rcases hsrc_guard with h0 | ⟨sb0, so0, hs0_eq, ⟨_, _, sblk0, hp0, hsb0, hsin0, _⟩⟩
                            · exfalso; omega
                            rw [hsrc_eq] at hs0_eq; injection hs0_eq with hb0 ho0; subst hb0; subst ho0
                            rw [hsrc_eq] at hp0; cases hp0
                            have hin0 := inBounds_iff.mp hsin0
                            have hszlt := sblk0.sizeLt; rw [ptrDiffLimit_val] at hszlt
                            obtain ⟨sblk_inf, hsb_inf⟩ := hsrc_blk_s1
                            exact ⟨sblk_inf, hsrc_blk_inf.trans (hsrc_blk_i.trans hsb_inf), hin0.1, by omega⟩
                          obtain ⟨_, _, h0_src, hlt63_src⟩ := hsz_src
                          have hoff_step : (Int64.ofInt (srcOff.toInt + ↑(len0Bv.toNat - (lenBv.toNat + availInBv.toNat)))).toInt =
                              srcOff.toInt + ↑(len0Bv.toNat - (lenBv.toNat + availInBv.toNat)) :=
                            int64_ofInt_toInt (by omega) (by omega)
                          have hni'_eq_clean : nextIn' = .ptr srcB (Int64.ofInt (srcOff.toInt + ↑(len0Bv.toNat - (lenBv_i.toNat + availInBv'.toNat)))) := by
                            rw [hni'_adv, hoff_step]; congr 2; omega
                          have hrd_adv : Readable m_inf nextIn' (lenBv_i.toNat + availInBv'.toNat) := by
                            rw [hni'_adv]
                            have h1 := readable_advance (hni_eq_s1 ▸ hrd_i_full) (d := availInBv_i.toNat - availIn') (by omega)
                            have hlen_sub : lenBv_i.toNat + availInBv_i.toNat - (availInBv_i.toNat - availIn') =
                                lenBv_i.toNat + availInBv'.toNat := by omega
                            rw [hlen_sub] at h1; exact h1
                          exact ⟨srcB, srcOff, hsrc_eq, hni'_eq_clean, hrd_adv, hsrc_ne_s, hsrc_ne_st, hsrc_ne_w', hsrc_ne_d⟩
                      · -- left0 = 0 → iw'.win? = none
                        intro hleft0_z
                        rcases hiw'_win_cases with heq_w | ⟨hlt_o, _⟩
                        · rw [heq_w, hiw_eq_old.2]; exact hleft0_win hleft0_z
                        · exfalso; omega
                      · -- Dest invariant after `inflate`
                        intro hleft0_pos
                        obtain ⟨dstB, dstOff, hdst_eq, hno_eq_s1, hwr_s1, hdst_ne_s, hdst_ne_st, hdst_ne_w⟩ :=
                          hdst_inv_s1 hleft0_pos
                        have hdst_meta : ∀ blk, mem1.blocks dstB = some blk →
                            ∃ blk', m_inf.blocks dstB = some blk' ∧ BlockMetaEq blk blk' := by
                          intro blk hb1
                          have hbi : mem_i.blocks dstB = some blk := (hmem_i_other dstB hdst_ne_s).trans hb1
                          obtain ⟨blk', hb', hm', _⟩ := heff_inf_clean.2.2.2.1 dstB blk hbi
                            (Or.inr (Or.inr (Or.inr ⟨hleft0_pos, by rw [hdst_eq]; rfl⟩))) id
                          exact ⟨blk', hb', hm'⟩
                        have hdst_ne_w' : ∀ wb, iw'.win? = some wb → dstB ≠ wb := by
                          intro wb hwb heq; subst heq
                          rcases hiw'_win_cases with heq_w | ⟨_, _, wb3, hwb3, hwb3_fresh_i, _, _, _, _⟩
                          · rw [heq_w, hiw_eq_old.2] at hwb; exact hdst_ne_w dstB hwb rfl
                          · rw [hwb] at hwb3; injection hwb3 with hweq3; subst hweq3
                            rcases hwr_s1 with ⟨_, _, dblk, hpeq, hdb1, _, _⟩
                            rw [hno_eq_s1] at hpeq; injection hpeq with hdeq _; subst hdeq
                            rw [hmem_i_other dstB hdst_ne_s, hdb1] at hwb3_fresh_i; cases hwb3_fresh_i
                        by_cases heq_ao : availOut' = availOutBv_i.toNat
                        · have hno'_eq := hao_eq_imp heq_ao
                          have hwr_inf : Writable m_inf nextOut' (leftBv_i.toNat + availOutBv'.toNat) := by
                            rw [hno'_eq, hno_eq_s1] at hwr_s1 ⊢
                            have hlen_eq : leftBv_i.toNat + availOutBv'.toNat = leftBv.toNat + availOutBv.toNat := by omega
                            rw [hlen_eq]
                            exact writable_of_blockMetaEq hwr_s1 hdst_meta
                          refine ⟨dstB, dstOff, hdst_eq, ?_, hwr_inf, hdst_ne_s, hdst_ne_st, hdst_ne_w'⟩
                          rw [hno'_eq, hno_eq_s1]; congr 2; omega
                        · have hlt_ao : availOut' < availOutBv_i.toNat := by omega
                          obtain ⟨ob, ooff, hno_ob, hno'_adv, _, _, _⟩ := hao_lt_imp hlt_ao
                          rw [hno_eq_s1] at hno_ob; injection hno_ob with hob hooff; subst hob; subst hooff
                          have hsz_dst : 0 ≤ dstOff.toInt ∧ dstOff.toInt + (left0Bv.toNat : Int) < 2 ^ 63 := by
                            rcases hdst_guard with h0 | ⟨db0, do0, hd0_eq, ⟨_, _, dblk0, hp0, _, _, hdin0⟩⟩
                            · exfalso; omega
                            rw [hdest1_eq hleft0_pos] at hdst_eq
                            rw [hdst_eq] at hd0_eq; injection hd0_eq with hb0 ho0; subst hb0; subst ho0
                            rw [hdst_eq] at hp0; cases hp0
                            have hin0 := inBounds_iff.mp hdin0
                            have hszlt := dblk0.sizeLt; rw [ptrDiffLimit_val] at hszlt
                            exact ⟨hin0.1, by omega⟩
                          have hoff_step : (Int64.ofInt (dstOff.toInt + ↑(left0Bv.toNat - (leftBv.toNat + availOutBv.toNat)))).toInt =
                              dstOff.toInt + ↑(left0Bv.toNat - (leftBv.toNat + availOutBv.toNat)) :=
                            int64_ofInt_toInt (by omega) (by omega)
                          have hno'_eq_clean : nextOut' = .ptr dstB (Int64.ofInt (dstOff.toInt + ↑(left0Bv.toNat - (leftBv_i.toNat + availOutBv'.toNat)))) := by
                            rw [hno'_adv, hoff_step]; congr 2; omega
                          have hwr_adv : Writable m_inf nextOut' (leftBv_i.toNat + availOutBv'.toNat) := by
                            rw [hno'_adv]
                            have hwr_full : Writable mem1 (.ptr dstB (Int64.ofInt (dstOff.toInt + ↑(left0Bv.toNat - (leftBv.toNat + availOutBv.toNat)))))
                                (leftBv_i.toNat + availOutBv_i.toNat) := by
                              rw [hsum_out]; exact hno_eq_s1 ▸ hwr_s1
                            have h1 := writable_advance hwr_full (d := availOutBv_i.toNat - availOut') (by omega) hdst_meta
                            have hlen_sub : leftBv_i.toNat + availOutBv_i.toNat - (availOutBv_i.toNat - availOut') =
                                leftBv_i.toNat + availOutBv'.toNat := by omega
                            rw [hlen_sub] at h1; exact h1
                          exact ⟨dstB, dstOff, hdst_eq, hno'_eq_clean, hwr_adv, hdst_ne_s, hdst_ne_st, hdst_ne_w'⟩
                    · -- Loop exits (`r_inf ≠ 0`)! Now execute the post-loop tail!
                      intro _
                      dsimp only [cfg, uncomprTU_fn_uncompress2_z, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
                      simp only [List.contains, List.elem, List.any, String.reduceBEq, Nat.reduceBEq,
                        Bool.false_eq_true, Bool.or_false, Bool.or_true, ↓reduceIte, beq_self_eq_true]
                      -- 12. `len += stream.avail_in; left += stream.avail_out;`
                      vc_unfold_to_loop
                      vc_member_read
                      vc_unfold_to_loop
                      vc_bind
                      vc_member_read
                      vc_unfold_to_loop
                      vc_bind
                      -- Compose `LocalEffect m1 m_inf`!
                      have hiw'_not_sb : streamBid ∉ iw'.ownedList := by
                        simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
                        rintro (h1 | h2)
                        · rw [hiw'_st] at h1; exact hiw0_ne_s h1.symm
                        · rcases hiw'_win_props with hnone | ⟨wb, hwb, _, hwb_ne_s, _, _, _⟩
                          · rw [hnone] at h2; cases h2
                          · rw [hwb] at h2; simp at h2; exact hwb_ne_s h2.symm
                      have hiw'_fresh_lib : HeapBlocksFreshFromLib m0 os0 iw'.ownedList := by
                        intro b hb
                        simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
                        rcases hb with rfl | h2
                        · rw [hiw'_st]; exact ⟨hiw0_m0, hiw0_err⟩
                        · rcases hiw'_win_props with hnone | ⟨wb, hwb, _, _, hwb_m0, hwb_err, _⟩
                          · rw [hnone] at h2; cases h2
                          · rw [hwb] at h2; simp at h2; subst h2; exact ⟨hwb_m0, hwb_err⟩
                      have hiw'_fresh_m1 : ∀ b ∈ iw'.ownedList, (m1.blocks b).isNone = true := by
                        intro b hb
                        simp only [InflateWitness.ownedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
                        rcases hb with rfl | h2
                        · rw [hiw'_st]; exact hiw0_fresh_m1
                        · rcases hiw'_win_props with hnone | ⟨wb, hwb, hwb_n8, _, _, _, _⟩
                          · rw [hnone] at h2; cases h2
                          · rw [hwb] at h2; simp at h2; subst h2
                            exact localEffect_none_of_post_none heff1_8 hwb_n8
                      have heff1_inf : LocalEffect m1 m_inf os os []
                          (fun b => b = streamBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest = some b))
                          (fun b => b ∈ iw'.ownedList) (fun _ => False) := by
                        have htr := heff1_8.trans heff_8_inf
                        refine localEffect_fold_mr htr (fun b hs1 htm => ?_) (fun b _ ha => ?_)
                        · rcases htm with htr_nil | (rfl | h2 | ⟨hn1, _⟩)
                          · exact False.elim (by rw [touchesBlock_append] at htr_nil; rcases htr_nil with h | h <;> exact touchesBlock_nil _ h)
                          · exact Or.inl rfl
                          · rcases h2 with rfl | rfl | ⟨hleft_p, hpb⟩
                            · exact Or.inl rfl
                            · cases hm1b : m1.blocks iw0.stBid <;> simp [hm1b] at hs1 hiw0_fresh_m1
                            · exact Or.inr ⟨hleft_p, by rwa [hdest1_eq hleft_p] at hpb⟩
                          · cases hm1b : m1.blocks b <;> simp [hm1b] at hs1 hn1
                        · rcases ha with ⟨rfl, _⟩ | hwb
                          · simp [InflateWitness.ownedList, hiw'_st]
                          · simp [InflateWitness.ownedList, hwb]
                      -- 13. `*sourceLen -= len;`
                      have hsl_not_mut : ¬ (slb = streamBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest = some slb)) := by
                        rintro (rfl | ⟨_, hpb⟩)
                        · exact hsl_ne_s rfl
                        · cases dest with
                          | ptr db doff =>
                            simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
                            exact hdj_d_sl slb doff sloff rfl rfl rfl
                          | _ => simp [PtrBlock] at hpb
                      have hsl_eq_inf : m_inf.blocks slb = m.blocks slb := by
                        rw [heff1_inf.2.2.1 slb (by simp [hsl_blk1]) (touchesBlock_nil _) hsl_not_mut id, hsl_blk1, hsl_blk]
                      have hsl_tc_inf : TypedCell prog.tags m_inf (.ptr slb sloff) (.int .u64) := by
                        rcases hsrcLen_cell_m with ⟨_, _, blk, _, hb, hp, hin, hal⟩
                        exact ⟨slb, sloff, blk, rfl, hsl_eq_inf.trans hb, hp, hin, hal⟩
                      have hsl_rv_inf : Sem.readVal prog.tags m_inf slb sloff zSizeTTy = some (.int .u64 len0Bv) := by
                        rw [readVal_eq_of_blocks_eq prog.tags hsl_eq_inf]; exact hsl_rv
                      vc_unfold_to_loop
                      refine ⟨⟨slblk, hsl_eq_inf.trans hsl_blk⟩, ?_⟩
                      rw [hsl_rv_inf]
                      vc_unfold_to_loop
                      let lenEndBv : BitVec IntKind.u64.bits :=
                        lenBv_i + BitVec.ofInt IntKind.u64.bits (availInBv'.toNat : Int)
                      let leftEndBv : BitVec IntKind.u64.bits :=
                        leftBv_i + BitVec.ofInt IntKind.u64.bits (availOutBv'.toNat : Int)
                      obtain ⟨m_sl, hwr_sl, hmut_sl, _, _, hsl_u64_end⟩ :=
                        typedCell_u64_writeVal (ty := zSizeTTy) rfl rfl hsl_tc_inf (len0Bv - lenEndBv)
                      have hwr_sl' : Sem.writeVal m_inf slb sloff zSizeTTy
                          (.int .u64 (BitVec.ofInt IntKind.u64.bits ((len0Bv - lenEndBv).toNat : Int))) = some m_sl := by
                        simpa using hwr_sl
                      rw [hwr_sl']
                      dsimp only
                      -- 14. `*destLen -= left;`
                      have hdl_not_mut : ¬ (dlb = streamBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest = some dlb)) := by
                        rintro (rfl | ⟨_, hpb⟩)
                        · exact hdl_ne_s rfl
                        · cases dest with
                          | ptr db doff =>
                            simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
                            exact hdj_d_dl dlb doff dloff rfl rfl rfl
                          | _ => simp [PtrBlock] at hpb
                      have hdl_eq_sl : m_sl.blocks dlb = m.blocks dlb := by
                        rw [hmut_sl.2.1 dlb hdl_ne_sl,
                          heff1_inf.2.2.1 dlb (by simp [hdl_blk1]) (touchesBlock_nil _) hdl_not_mut id, hdl_blk1, hdl_blk]
                      have hdl_tc_sl : TypedCell prog.tags m_sl (.ptr dlb dloff) (.int .u64) := by
                        rcases hdl_cell_m with ⟨_, _, blk, _, hb, hp, hin, hal⟩
                        exact ⟨dlb, dloff, blk, rfl, hdl_eq_sl.trans hb, hp, hin, hal⟩
                      have hdl_rv_sl : Sem.readVal prog.tags m_sl dlb dloff zSizeTTy = some (.int .u64 left0Bv) := by
                        rw [readVal_eq_of_blocks_eq prog.tags hdl_eq_sl]; exact hdl_rv
                      vc_unfold_to_loop
                      refine ⟨⟨dlblk, hdl_eq_sl.trans hdl_blk⟩, ?_⟩
                      rw [hdl_rv_sl]
                      vc_unfold_to_loop
                      obtain ⟨m_dl, hwr_dl, hmut_dl, _, _, hdl_u64_end⟩ :=
                        typedCell_u64_writeVal (ty := zSizeTTy) rfl rfl hdl_tc_sl (left0Bv - leftEndBv)
                      have hwr_dl' : Sem.writeVal m_sl dlb dloff zSizeTTy
                          (.int .u64 (BitVec.ofInt IntKind.u64.bits ((left0Bv - leftEndBv).toNat : Int))) = some m_dl := by
                        simpa using hwr_dl
                      rw [hwr_dl']
                      dsimp only
                      -- Preserve `InflateStateInv`, `LibGlobalsOk`, `TypedCell stream`, `LocalEffect` across `*sourceLen -= len; *destLen -= left`
                      have hlib_dl : LibGlobalsOk prog gEnv m0 os0 m_dl os :=
                        memMutRange_libGlobalsOk_of_rw
                          (memMutRange_libGlobalsOk_of_rw hlib_inf hmut_sl (hsl_eq_inf.trans hsl_blk) hsl_perm)
                          hmut_dl (hdl_eq_sl.trans hdl_blk) hdl_perm
                      have h_sl_not_iw : slb ∉ iw'.ownedList := fun hm => by
                        have hfn := hiw'_fresh_m1 slb hm
                        rw [hsl_blk1] at hfn; cases hfn
                      have h_dl_not_iw : dlb ∉ iw'.ownedList := fun hm => by
                        have hfn := hiw'_fresh_m1 dlb hm
                        rw [hdl_blk1] at hfn; cases hfn
                      have hs_blk_dl : m_dl.blocks streamBid = m_inf.blocks streamBid :=
                        (hmut_dl.2.1 streamBid hdl_ne_s.symm).trans (hmut_sl.2.1 streamBid hsl_ne_s.symm)
                      have htc_dl : TypedCell prog.tags m_dl (.ptr streamBid 0) (.structTy "z_stream_s") := by
                        rcases htc_inf with ⟨_, _, blk, _, hb, hp, hin, hal⟩
                        exact ⟨streamBid, 0, blk, rfl, hs_blk_dl.trans hb, hp, hin, hal⟩
                      have hiw'_inv_dl : InflateStateInv prog.tags gEnv m_dl (.ptr streamBid 0) iw' := by
                        refine InflateStateInv.congr_blocks rfl ?_
                          ⟨readField?_congr_block prog.tags hs_blk_dl, readField?_congr_block prog.tags hs_blk_dl,
                           readField?_congr_block prog.tags hs_blk_dl, readField?_congr_block prog.tags hs_blk_dl⟩ ?_ hiw'_inv
                        · intro b hb
                          exact (hmut_dl.2.1 b (fun heq => h_dl_not_iw (heq ▸ hb))).trans
                            (hmut_sl.2.1 b (fun heq => h_sl_not_iw (heq ▸ hb)))
                        · intro b blk hb _ hro
                          have hne_sl : b ≠ slb := by
                            intro heq; subst heq; rw [hsl_eq_inf, hsl_blk] at hb; cases hb; rw [hsl_perm] at hro; cases hro
                          have hne_dl : b ≠ dlb := by
                            intro heq; subst heq
                            have hdl_inf : m_inf.blocks dlb = some dlblk := by
                              rw [heff1_inf.2.2.1 dlb (by simp [hdl_blk1]) (touchesBlock_nil _) hdl_not_mut id, hdl_blk1]
                            rw [hdl_inf] at hb; cases hb; rw [hdl_perm] at hro; cases hro
                          exact (hmut_dl.2.1 b hne_dl).trans (hmut_sl.2.1 b hne_sl)
                      have heff1_dl : LocalEffect m1 m_dl os os []
                          (fun b => b = streamBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest = some b) ∨ b = dlb ∨ b = slb)
                          (fun b => b ∈ iw'.ownedList) (fun _ => False) := by
                        have h1 := heff1_inf.mono (fun _ _ h => h) (fun _ h => h)
                          (fun b hb => hb.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) (fun _ h => h)
                        have h2 := h1.step_memMutRange_gen hmut_sl (by rw [hsl_eq_inf, hsl_blk]; rfl)
                          (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
                        exact h2.step_memMutRange_gen hmut_dl (by rw [hdl_eq_sl, hdl_blk]; rfl)
                          (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
                      -- 15. `inflateEnd(&stream);`
                      vc_unfold_to_loop
                      have hgl_ie : prog.globalEnv.lookup "inflateEnd" = none := by
                        rw [h.globalEnv_eq]; exact h.base.gEnv_lookup_none "inflateEnd" (by decide)
                      have hen_ie : Sem.enumConst? prog.tags "inflateEnd" = none := by
                        rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
                      rw [hgl_ie, hen_ie, h.prog_fnProtos_inflateEnd]
                      vc_unfold_to_loop
                      have hspec_ie : (uncompress2ZSpecs hi).toContracts "inflateEnd" = some hi.inflateEnd.spec.toContract := by
                        simp [uncompress2ZSpecs, SpecEnv.toContracts, hi.inflateEnd.sym_eq,
                          Zlib.Inflate.inflateTU_fn_inflateEnd]
                      rw [hspec_ie]
                      refine ⟨by rw [hi.inflateEnd.variadic_eq]; rfl,
                        by rw [hi.inflateEnd.retTy_eq]; rfl,
                        by rw [hi.inflateEnd.paramTys_eq]; rfl,
                        rfl, ?_⟩
                      vc_unfold_to_loop
                      have hco_ie : Sem.coerceCallArgs m_dl hi.inflateEnd.spec.paramTys hi.inflateEnd.spec.variadic
                          [(.ptr streamBid 0, .ptr zStreamTypedefTy)] = some [.ptr streamBid 0] := by
                        rw [hi.inflateEnd.paramTys_eq, hi.inflateEnd.variadic_eq]
                        exact coerceCallArgs_inflateEnd
                      rw [hco_ie]
                      dsimp only
                      refine ⟨?_, ?_⟩
                      · -- Precondition `InflateEndPre`
                        rw [hi.inflateEnd.pre_eq]
                        exact ⟨hlib_dl, .ptr streamBid 0, streamBid, 0, iw', rfl, rfl,
                          htc_dl, hiw'_inv_dl, hiw'_not_sb, hiw'_fresh_lib⟩
                      · -- Postcondition `FrozenInflateEndPost`
                        intro rv_ie m_ie os_ie hpost_ie
                        rw [hi.inflateEnd.post_eq] at hpost_ie
                        rcases hpost_ie with ⟨⟨_, hos_ie, hlib_ie, _, sb_ie, soff_ie, iw_ie, hargs_ie, hptr_ie,
                          _, _, _, _, _, _, _⟩, sb2_ie, soff2_ie, iw2_ie, hargs2_ie, hiw2_inv, heff_ie⟩
                        subst hos_ie
                        injection hargs2_ie with hptr2_ie; injection hptr2_ie with hsb2_eq hsoff2_eq
                        subst hsb2_eq; subst hsoff2_eq
                        have hu_ie := inflateStateInv_win_unique hiw2_inv hiw'_inv_dl
                        have hown_ie_eq : iw2_ie.ownedList = iw'.ownedList := by
                          simp [InflateWitness.ownedList, hu_ie.1, hu_ie.2]
                        -- Compose `heff1_dl` with `heff_ie`: `alloced` and `freed` cancel completely!
                        have heff1_ie : LocalEffect m1 m_ie os os []
                            (fun b => b = streamBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest = some b) ∨ b = dlb ∨ b = slb)
                            (fun _ => False) (fun _ => False) := by
                          have htr := heff1_dl.trans heff_ie
                          have hfr_false : ∀ b, (False ∨ (b ∈ iw2_ie.ownedList ∧ (m1.blocks b).isSome = true)) → False := by
                            rintro b (hf | ⟨hmem, hs1⟩)
                            · exact hf
                            · rw [hown_ie_eq] at hmem
                              have hn1 := hiw'_fresh_m1 b hmem
                              cases hm1b : m1.blocks b <;> simp [hm1b] at hs1 hn1
                          have htr_fr : LocalEffect m1 m_ie os os
                              ([] ++ [(streamBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + 112)])
                              (fun b => (b = streamBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest = some b) ∨ b = dlb ∨ b = slb) ∨
                                False ∨ ((m1.blocks b).isNone = true ∧ b ∈ iw'.ownedList))
                              (fun b => (b ∈ iw'.ownedList ∧ ¬ (b ∈ iw2_ie.ownedList)) ∨ False)
                              (fun _ => False) := by
                            rcases htr with ⟨h1, h2, h3, h4, _, h6⟩
                            refine ⟨h1, h2,
                              fun b hs hnt hnm _ => h3 b hs hnt hnm (hfr_false b),
                              fun b blk hb htm _ => h4 b blk hb htm (hfr_false b),
                              fun _ hf => False.elim hf, h6⟩
                          refine localEffect_fold_mr htr_fr (fun b hs1 htm => ?_) (fun b _ ha => ?_)
                          · rcases htm with hmr | (hmb1 | hf | ⟨hn1, _⟩)
                            · rcases hmr with ⟨r, hr, hrb⟩
                              simp only [List.nil_append, List.mem_singleton] at hr; subst hr
                              exact Or.inl hrb.symm
                            · exact hmb1
                            · exact False.elim hf
                            · cases hm1b : m1.blocks b <;> simp [hm1b] at hs1 hn1
                          · rcases ha with ⟨hmem, hnot⟩ | hf
                            · exact hnot (hown_ie_eq.symm ▸ hmem)
                            · exact hf
                        have hstk_ie_s : ∃ blk, m_ie.blocks streamBid = some blk ∧ blk.kind = .stack := by
                          obtain ⟨sblk, hsblk, hsk⟩ := hstream_stk1
                          obtain ⟨blk', hb', hmeta, _⟩ := heff1_ie.2.2.2.1 streamBid sblk hsblk (Or.inr (Or.inl rfl)) id
                          exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
                        have heff_final : LocalEffect m (m_ie.freeStack [streamBid]) os os []
                            (Uncompress2ZMut m dest (.ptr dlb dloff) (.ptr slb sloff))
                            (fun _ => False) (fun _ => False) :=
                          localEffect_freeStack hslot_s heff1_ie
                            (fun b hb => by simp only [List.mem_singleton] at hb; subst b; exact hstk_ie_s)
                            (fun b hsm hmb => by
                              rcases hmb with rfl | ⟨hleft_p, hpb⟩ | rfl | rfl
                              · rw [m.fresh streamBid hle_s] at hsm; cases hsm
                              · exact Or.inl ⟨left0Bv.toNat, hdl_u64, hleft_p, hpb⟩
                              · exact Or.inr (Or.inl rfl)
                              · exact Or.inr (Or.inr rfl))
                        have hlib_final : LibGlobalsOk prog gEnv m0 os0 (m_ie.freeStack [streamBid]) os := by
                          have hdrop_eq : ∀ b, (m_ie.freeStack [streamBid]).blocks b = (dropBlks m_ie [streamBid]).blocks b := by
                            intro b
                            by_cases hbm : b = streamBid
                            · subst b; obtain ⟨blk', hb', hk'⟩ := hstk_ie_s
                              rw [freeStack_blocks_mem_stack m_ie [streamBid] (List.mem_singleton_self _) hb' hk',
                                dropBlks_blocks_mem m_ie [streamBid] (List.mem_singleton_self _)]
                            · rw [freeStack_blocks_not_mem m_ie [streamBid] (by simpa using hbm),
                                dropBlks_blocks_not_mem m_ie [streamBid] (by simpa using hbm)]
                          exact libGlobalsOk_of_blocks_eq (hslot_s.drop_libGlobalsOk hlib0 hlib_ie) hdrop_eq
                        have hsl_u64_final : readU64? (m_ie.freeStack [streamBid]) (.ptr slb sloff) =
                            some (len0Bv - lenEndBv).toNat := by
                          have heq : (m_ie.freeStack [streamBid]).blocks slb = m_sl.blocks slb := by
                            rw [freeStack_blocks_not_mem _ _ (by simpa using hsl_ne_s)]
                            have hnt : ¬ TouchesBlock [(streamBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + 112)] slb := by
                              rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hsl_ne_s hrb.symm
                            have hnf : ¬ (slb ∈ iw2_ie.ownedList) := by rw [hown_ie_eq]; exact h_sl_not_iw
                            have hmsl_some : (m_dl.blocks slb).isSome = true := by
                              rw [hmut_dl.2.1 slb hdl_ne_sl.symm]
                              obtain ⟨blk', hb', _, _⟩ := hmut_sl.2.2 slblk (hsl_eq_inf.trans hsl_blk)
                              simp [hb']
                            rw [heff_ie.2.2.1 slb hmsl_some hnt id hnf, hmut_dl.2.1 slb hdl_ne_sl.symm]
                          rw [readU64?_congr_block heq]; exact hsl_u64_end
                        have hdl_u64_final : readU64? (m_ie.freeStack [streamBid]) (.ptr dlb dloff) =
                            some (left0Bv - leftEndBv).toNat := by
                          have heq : (m_ie.freeStack [streamBid]).blocks dlb = m_dl.blocks dlb := by
                            rw [freeStack_blocks_not_mem _ _ (by simpa using hdl_ne_s)]
                            have hnt : ¬ TouchesBlock [(streamBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + 112)] dlb := by
                              rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hdl_ne_s hrb.symm
                            have hnf : ¬ (dlb ∈ iw2_ie.ownedList) := by rw [hown_ie_eq]; exact h_dl_not_iw
                            have hmdl_some : (m_dl.blocks dlb).isSome = true := by
                              obtain ⟨blk', hb', _, _⟩ := hmut_dl.2.2 dlblk (hdl_eq_sl.trans hdl_blk)
                              simp [hb']
                            exact heff_ie.2.2.1 dlb hmdl_some hnt id hnf
                          rw [readU64?_congr_block heq]; exact hdl_u64_end
                        have hret_any : ∀ rv_fin : BitVec IntKind.i32.bits,
                            Uncompress2ZPost prog gEnv m0 os0 m os
                              [dest, .ptr dlb dloff, source, .ptr slb sloff]
                              (.int .i32 rv_fin) (m_ie.freeStack [streamBid]) os := fun rv_fin =>
                          ⟨rfl, hlib_final, dest, .ptr dlb dloff, source, .ptr slb sloff, rv_fin,
                            rfl, rfl, heff_final, Or.inr ⟨_, hsl_u64_final⟩, Or.inr ⟨_, hdl_u64_final⟩⟩
                        -- 16. `return err == 1 ? 0 : err == 2 ? -3 : err == -5 && len == 0 ? -3 : err;`
                        vc_unfold_to_loop
                        vc_branch
                        · intro _; exact hret_any _
                        · intro _
                          vc_unfold_to_loop
                          vc_branch
                          · intro _; exact hret_any _
                          · intro _
                            vc_unfold_to_loop
                            vc_branch
                            · intro _
                              vc_unfold_to_loop
                              vc_branch
                              · intro _; exact hret_any _
                              · intro _; exact hret_any _
                            · intro _; exact hret_any _
                -- Continuation AFTER `if (stream.avail_out == 0)`: executes `if (stream.avail_in == 0)` then `hafter_in`
                have hafter_out : ∀ (mem_o : Mem) (leftBv_o : BitVec IntKind.u64.bits)
                    (availOutBv_o : BitVec IntKind.u32.bits),
                    leftBv_o.toNat + availOutBv_o.toNat = leftBv.toNat + availOutBv.toNat →
                    LibGlobalsOk prog gEnv m0 os0 mem_o os →
                    (∃ sblk, mem_o.blocks streamBid = some sblk ∧ sblk.kind = .stack) →
                    StructAt prog.tags mem_o streamBid 0 zStreamSchema true
                      ((FieldVals.empty.set "avail_in" (.int .u32 availInBv)).set "avail_out" (.int .u32 availOutBv_o)) →
                    InflateStateInv prog.tags gEnv mem_o (.ptr streamBid 0) iw →
                    (∃ ti, readNatField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "total_in" = some ti) →
                    (∃ to_, readNatField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "total_out" = some to_) →
                    readField? prog.tags mem_o (.ptr iw.stBid 0) "inflate_state" "head" = some .null →
                    readField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "next_in" = some nextIn →
                    readNatField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "avail_in" = some availInBv.toNat →
                    readField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "next_out" = some nextOut →
                    readNatField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "avail_out" = some availOutBv_o.toNat →
                    (∀ b, b ≠ streamBid → mem_o.blocks b = mem1.blocks b) →
                    LocalEffect m8 mem_o os os []
                      (fun b => b = streamBid ∨ b = iw0.stBid ∨ (left0Bv.toNat > 0 ∧ PtrBlock dest1 = some b))
                      (fun b => iw.win? = some b) (fun _ => False) →
                    vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                      prog.globalEnv (.int .i32)
                      { normal := fun s2 => vcExprR prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                          prog.globalEnv s2 [] [] (.binary .eq (.var "err") (.lit 0))
                          (fun vc _ s3 _ _ => vcBranch vc
                            (uncompress2ZMeas prog.tags s3 < n_loop ∧
                              uncompress2ZLoopInv prog gEnv m0 os0
                                { regs := [("left", .int .u64 left0Bv, zSizeTTy), ("len", .int .u64 len0Bv, zSizeTTy),
                                    ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                                    ("err", .int .i32 0, .int .i32),
                                    ("sourceLen", .ptr slb sloff, zSizeTPtrTy), ("source", source, constBytefPtrTy),
                                    ("destLen", .ptr dlb dloff, zSizeTPtrTy), ("dest", dest1, bytefPtrTy)],
                                  stack := [("stream", streamBid, zStreamTypedefTy)], mem := m8, os := os }
                                (uncompress2ZMeas prog.tags s3) s3)
                            (vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                              prog.globalEnv (.int .i32)
                              { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                                  [dest, .ptr dlb dloff, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
                                onBreak := fun _ => False
                                onContinue := fun _ => False
                                onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                                  [dest, .ptr dlb dloff, source, .ptr slb sloff] rv m' os'
                                onGoto := fun _ _ => False }
                              s3
                              (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
                               | .block (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest) => rest
                               | _ => [])))
                        onBreak := fun _ => False
                        onContinue := fun _ => False
                        onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, .ptr dlb dloff, source, .ptr slb sloff] rv m' os'
                        onGoto := fun _ _ => False }
                      { regs := [("left", .int .u64 leftBv_o, zSizeTTy), ("len", .int .u64 lenBv, zSizeTTy),
                          ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                          ("err", .int .i32 errBv, .int .i32),
                          ("sourceLen", .ptr slb sloff, zSizeTPtrTy), ("source", source, constBytefPtrTy),
                          ("destLen", .ptr dlb dloff, zSizeTPtrTy), ("dest", dest1, bytefPtrTy)],
                        stack := [("stream", streamBid, zStreamTypedefTy)], mem := mem_o, os := os }
                      [(.ifStmt (.binary .eq (.member (.var "stream") "avail_in") (.lit 0))
                          (.block [
                            .expr (.assign .eq (.member (.var "stream") "avail_in")
                              (.cond (.binary .gt (.var "len") (.cast zSizeTTy (.var "max")))
                                (.var "max") (.cast (.typedef "uInt" (.int .u32)) (.var "len")))),
                            .expr (.assign .subEq (.var "len") (.member (.var "stream") "avail_in"))])
                          none),
                       (.expr (.assign .eq (.var "err") (.call (.var "inflate") [.addrOf (.var "stream"), .lit 0])))] := by
                  intro mem_o leftBv_o availOutBv_o hsum_out hlib_o hstk_o hs_o hiw_inv_o
                    htot_in_o htot_out_o hhead_o hnext_in_o havail_in_o hnext_out_o havail_out_o
                    hmem_o_other heff_8_o
                  -- Step `if (stream.avail_in == 0)`
                  vc_unfold_to_loop
                  vc_member_read
                  vc_unfold_to_loop
                  vc_branch
                  · -- `availInBv == 0`: refill `stream.avail_in` and subtract from `len`
                    intro hai_z
                    have hai0 : availInBv.toNat = 0 := by
                      have : availInBv = 0 := by simpa using hai_z
                      simp [this]
                    have h_refill_in : ∀ (chunkIn : BitVec IntKind.u32.bits),
                        chunkIn.toNat ≤ lenBv.toNat →
                        vcAssignPlaceFinish prog Zlib.Spec.zlibPointerConfig .eq
                          { regs := [("left", .int .u64 leftBv_o, zSizeTTy), ("len", .int .u64 lenBv, zSizeTTy),
                              ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                              ("err", .int .i32 errBv, .int .i32),
                              ("sourceLen", .ptr slb sloff, zSizeTPtrTy), ("source", source, constBytefPtrTy),
                              ("destLen", .ptr dlb dloff, zSizeTPtrTy), ("dest", dest1, bytefPtrTy)],
                            stack := [("stream", streamBid, zStreamTypedefTy)], mem := mem_o, os := os }
                          [] [] streamBid (Int64.ofInt ((0 : Int64).toInt + 8)) (.typedef "uInt" (.int .u32))
                          (.int .u32 chunkIn) (.typedef "uInt" (.int .u32))
                          (fun _ _ s3 _ _ => vcStmtGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                            prog.globalEnv (.int .i32)
                            { normal := fun s4 => vcStmtGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                                prog.globalEnv (.int .i32) _ (s4.exitBlock 8 1)
                                (.expr (.assign .eq (.var "err") (.call (.var "inflate") [.addrOf (.var "stream"), .lit 0])))
                              onBreak := fun _ => False
                              onContinue := fun _ => False
                              onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                                [dest, .ptr dlb dloff, source, .ptr slb sloff] rv m' os'
                              onGoto := fun _ _ => False }
                            s3 (.expr (.assign .subEq (.var "len") (.member (.var "stream") "avail_in")))) := by
                      intro chunkIn hch_le
                      vc_member_write
                      vc_unfold_to_loop
                      refine ⟨⟨chunkIn, rfl⟩, fun mem_i hmut_ai hs_i hai_rd => ?_⟩
                      have hs_some_o : (mem_o.blocks streamBid).isSome = true := by
                        rcases hstk_o with ⟨b, hb, _⟩; simp [hb]
                      have hstk_i : ∃ sblk, mem_i.blocks streamBid = some sblk ∧ sblk.kind = .stack := by
                        obtain ⟨sblk, hsblk, hsk⟩ := hstk_o
                        obtain ⟨blk', hb', hmeta, _⟩ := hmut_ai.2.2 sblk hsblk
                        exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
                      have hlib_i : LibGlobalsOk prog gEnv m0 os0 mem_i os :=
                        memMutRange_libGlobalsOk hlib_o hmut_ai hm0_s herr_s
                      have hiw_inv_i : InflateStateInv prog.tags gEnv mem_i (.ptr streamBid 0) iw :=
                        inflateStateInv_of_zStream_low_write h hmut_ai hs_some_o (by decide) hiw_not_sb hstk_o hiw_inv_o
                      have htot_in_i : ∃ ti, readNatField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "total_in" = some ti := by
                        rcases htot_in_o with ⟨ti, hti⟩
                        exact ⟨ti, by rw [readNatField?_zStream_of_memMutRange_disj h hmut_ai hs_some_o (fld := "total_in") rfl (Or.inr (by decide)), hti]⟩
                      have htot_out_i : ∃ to_, readNatField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "total_out" = some to_ := by
                        rcases htot_out_o with ⟨to_, hto⟩
                        exact ⟨to_, by rw [readNatField?_zStream_of_memMutRange_disj h hmut_ai hs_some_o (fld := "total_out") rfl (Or.inr (by decide)), hto]⟩
                      have hhead_i : readField? prog.tags mem_i (.ptr iw.stBid 0) "inflate_state" "head" = some .null := by
                        rw [readField?_congr_block prog.tags (hmut_ai.2.1 iw.stBid (by rw [hiw_st]; exact hiw0_ne_s)), hhead_o]
                      have hnext_in_i : readField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "next_in" = some nextIn := by
                        rw [readField?_zStream_of_memMutRange_disj h hmut_ai hs_some_o (fld := "next_in") rfl (Or.inl (by decide)), hnext_in_o]
                      have havail_in_i : readNatField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "avail_in" = some chunkIn.toNat := by
                        unfold readNatField? readField?; dsimp only [bind, Option.bind]
                        have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome (f := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩) (by simp [zStreamSchema])
                        simp only [zStreamSchema] at hfl; rw [hfl, hai_rd]; simp [IntKind.signed]
                      have hnext_out_i : readField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "next_out" = some nextOut := by
                        rw [readField?_zStream_of_memMutRange_disj h hmut_ai hs_some_o (fld := "next_out") rfl (Or.inr (by decide)), hnext_out_o]
                      have havail_out_i : readNatField? prog.tags mem_i (.ptr streamBid 0) "z_stream_s" "avail_out" = some availOutBv_o.toNat := by
                        rw [readNatField?_zStream_of_memMutRange_disj h hmut_ai hs_some_o (fld := "avail_out") rfl (Or.inr (by decide)), havail_out_o]
                      have hmem_i_other : ∀ b, b ≠ streamBid → mem_i.blocks b = mem1.blocks b := fun b hne =>
                        (hmut_ai.2.1 b hne).trans (hmem_o_other b hne)
                      have heff_8_i := heff_8_o.step_memMutRange_gen hmut_ai hs_some_o (Or.inl (Or.inl rfl))
                      -- `len -= stream.avail_in;`
                      vc_unfold_to_loop
                      vc_member_read
                      vc_unfold_to_loop
                      vc_bind
                      simp only [SymState.exitBlock, List.drop, Nat.sub_self, List.length]
                      have hsub_nat : (lenBv - BitVec.ofInt IntKind.u64.bits (chunkIn.toNat : Int)).toNat + chunkIn.toNat =
                          lenBv.toNat + availInBv.toNat := by
                        have hch_lt : chunkIn.toNat < 2 ^ 64 := Nat.lt_trans chunkIn.isLt (by decide)
                        have hof_nat : (BitVec.ofInt IntKind.u64.bits (chunkIn.toNat : Int)).toNat = chunkIn.toNat := by
                          rw [BitVec.toNat_ofInt]; simp [IntKind.bits, Nat.mod_eq_of_lt hch_lt]
                        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hof_nat]; exact hch_le), hof_nat]
                        omega
                      obtain ⟨_, _, hao_rv_i⟩ := readVal_u32_of_readNatField?_zStream h (fld := "avail_out") rfl rfl havail_out_i
                      have hs_i_norm : StructAt prog.tags mem_i streamBid 0 zStreamSchema true
                          ((FieldVals.empty.set "avail_in" (.int .u32 chunkIn)).set "avail_out" (.int .u32 availOutBv_o)) :=
                        structAt_zStream_with_avails h (structAt_to_typedCell_zStream hs_i) hai_rd
                          (by simpa [BitVec.eq_of_toNat_eq] using hao_rv_i)
                      exact hafter_in mem_i (lenBv - BitVec.ofInt IntKind.u64.bits (chunkIn.toNat : Int)) leftBv_o
                        chunkIn availOutBv_o hsub_nat hsum_out hlib_i hstk_i hs_i_norm hiw_inv_i
                        htot_in_i htot_out_i hhead_i hnext_in_i havail_in_i hnext_out_i havail_out_i
                        hmem_i_other heff_8_i
                    vc_unfold_to_loop
                    vc_member_write
                    vc_unfold_to_loop
                    vc_branch
                    · intro hgt_max
                      have hle_m : (BitVec.ofInt IntKind.u32.bits (-1)).toNat ≤ lenBv.toNat := by
                        rw [bv_u32_neg1_toNat]; bv_omega
                      exact h_refill_in (BitVec.ofInt IntKind.u32.bits (-1)) hle_m
                    · intro hle_max
                      have hle_u32 : lenBv.toNat ≤ 4294967295 := by bv_omega
                      have hcast_nat : (BitVec.ofInt IntKind.u32.bits (lenBv.toNat : Int)).toNat = lenBv.toNat := by
                        rw [BitVec.toNat_ofInt]; simp [IntKind.bits, Nat.mod_eq_of_lt (show lenBv.toNat < 2 ^ 32 by omega)]
                      exact h_refill_in (BitVec.ofInt IntKind.u32.bits (lenBv.toNat : Int)) (by omega)
                  · -- `availInBv ≠ 0`: fall straight through to `hafter_in`
                    intro _
                    exact hafter_in mem_o lenBv leftBv_o availInBv availOutBv_o rfl hsum_out
                      hlib_o hstk_o hs_o hiw_inv_o htot_in_o htot_out_o hhead_o
                      hnext_in_o havail_in_o hnext_out_o havail_out_o hmem_o_other heff_8_o
                -- Step `if (stream.avail_out == 0)` inside the loop body!
                vc_unfold_to_loop
                vc_member_read
                vc_unfold_to_loop
                vc_branch
                · -- `availOutBv == 0`: refill `stream.avail_out` and subtract from `left`
                  intro hao_z
                  have hao0 : availOutBv.toNat = 0 := by
                    have : availOutBv = 0 := by simpa using hao_z
                    simp [this]
                  have h_refill_out : ∀ (chunkOut : BitVec IntKind.u32.bits),
                      chunkOut.toNat ≤ leftBv.toNat →
                      vcAssignPlaceFinish prog Zlib.Spec.zlibPointerConfig .eq
                        { regs := [("left", .int .u64 leftBv, zSizeTTy), ("len", .int .u64 lenBv, zSizeTTy),
                            ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
                            ("err", .int .i32 errBv, .int .i32),
                            ("sourceLen", .ptr slb sloff, zSizeTPtrTy), ("source", source, constBytefPtrTy),
                            ("destLen", .ptr dlb dloff, zSizeTPtrTy), ("dest", dest1, bytefPtrTy)],
                          stack := [("stream", streamBid, zStreamTypedefTy)], mem := mem1, os := os }
                        [] [] streamBid (Int64.ofInt ((0 : Int64).toInt + 32)) (.typedef "uInt" (.int .u32))
                        (.int .u32 chunkOut) (.typedef "uInt" (.int .u32))
                        (fun _ _ s3 _ _ => vcStmtGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                          prog.globalEnv (.int .i32)
                          { normal := fun s4 => vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                              prog.globalEnv (.int .i32) _ (s4.exitBlock 8 1)
                              [(.ifStmt (.binary .eq (.member (.var "stream") "avail_in") (.lit 0))
                                  (.block [
                                    .expr (.assign .eq (.member (.var "stream") "avail_in")
                                      (.cond (.binary .gt (.var "len") (.cast zSizeTTy (.var "max")))
                                        (.var "max") (.cast (.typedef "uInt" (.int .u32)) (.var "len")))),
                                    .expr (.assign .subEq (.var "len") (.member (.var "stream") "avail_in"))])
                                  none),
                               (.expr (.assign .eq (.var "err") (.call (.var "inflate") [.addrOf (.var "stream"), .lit 0])))]
                            onBreak := fun _ => False
                            onContinue := fun _ => False
                            onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                              [dest, .ptr dlb dloff, source, .ptr slb sloff] rv m' os'
                            onGoto := fun _ _ => False }
                          s3 (.expr (.assign .subEq (.var "left") (.member (.var "stream") "avail_out")))) := by
                    intro chunkOut hch_le
                    vc_member_write
                    vc_unfold_to_loop
                    refine ⟨⟨chunkOut, rfl⟩, fun mem_o hmut_ao hs_o hao_rd => ?_⟩
                    have hs_some_1 : (mem1.blocks streamBid).isSome = true := by
                      rcases hstream_stk_s1 with ⟨b, hb, _⟩; simp [hb]
                    have hstk_o : ∃ sblk, mem_o.blocks streamBid = some sblk ∧ sblk.kind = .stack := by
                      obtain ⟨sblk, hsblk, hsk⟩ := hstream_stk_s1
                      obtain ⟨blk', hb', hmeta, _⟩ := hmut_ao.2.2 sblk hsblk
                      exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
                    have hlib_o : LibGlobalsOk prog gEnv m0 os0 mem_o os :=
                      memMutRange_libGlobalsOk hlib_s1 hmut_ao hm0_s herr_s
                    have hiw_inv_o : InflateStateInv prog.tags gEnv mem_o (.ptr streamBid 0) iw :=
                      inflateStateInv_of_zStream_low_write h hmut_ao hs_some_1 (by decide) hiw_not_sb hstream_stk_s1 hiw_inv
                    have htot_in_o : ∃ ti, readNatField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "total_in" = some ti := by
                      rcases htot_in_s1 with ⟨ti, hti⟩
                      exact ⟨ti, by rw [readNatField?_zStream_of_memMutRange_disj h hmut_ao hs_some_1 (fld := "total_in") rfl (Or.inl (by decide)), hti]⟩
                    have htot_out_o : ∃ to_, readNatField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "total_out" = some to_ := by
                      rcases htot_out_s1 with ⟨to_, hto⟩
                      exact ⟨to_, by rw [readNatField?_zStream_of_memMutRange_disj h hmut_ao hs_some_1 (fld := "total_out") rfl (Or.inr (by decide)), hto]⟩
                    have hhead_o : readField? prog.tags mem_o (.ptr iw.stBid 0) "inflate_state" "head" = some .null := by
                      rw [readField?_congr_block prog.tags (hmut_ao.2.1 iw.stBid (by rw [hiw_st]; exact hiw0_ne_s)), hhead_s1]
                    have hnext_in_o : readField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "next_in" = some nextIn := by
                      rw [readField?_zStream_of_memMutRange_disj h hmut_ao hs_some_1 (fld := "next_in") rfl (Or.inl (by decide)), hnext_in_s1]
                    have havail_in_o : readNatField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "avail_in" = some availInBv.toNat := by
                      rw [readNatField?_zStream_of_memMutRange_disj h hmut_ao hs_some_1 (fld := "avail_in") rfl (Or.inl (by decide)), havail_in_s1]
                    have hnext_out_o : readField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "next_out" = some nextOut := by
                      rw [readField?_zStream_of_memMutRange_disj h hmut_ao hs_some_1 (fld := "next_out") rfl (Or.inl (by decide)), hnext_out_s1]
                    have havail_out_o : readNatField? prog.tags mem_o (.ptr streamBid 0) "z_stream_s" "avail_out" = some chunkOut.toNat := by
                      unfold readNatField? readField?; dsimp only [bind, Option.bind]
                      have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome (f := ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩) (by simp [zStreamSchema])
                      simp only [zStreamSchema] at hfl; rw [hfl, hao_rd]; simp [IntKind.signed]
                    have heff_8_o := heff_s0_s1.step_memMutRange_gen hmut_ao hs_some_1 (Or.inl (Or.inl rfl))
                    -- `left -= stream.avail_out;`
                    vc_unfold_to_loop
                    vc_member_read
                    vc_unfold_to_loop
                    vc_bind
                    simp only [SymState.exitBlock, List.drop, Nat.sub_self, List.length]
                    have hsub_nat : (leftBv - BitVec.ofInt IntKind.u64.bits (chunkOut.toNat : Int)).toNat + chunkOut.toNat =
                        leftBv.toNat + availOutBv.toNat := by
                      have hch_lt : chunkOut.toNat < 2 ^ 64 := Nat.lt_trans chunkOut.isLt (by decide)
                      have hof_nat : (BitVec.ofInt IntKind.u64.bits (chunkOut.toNat : Int)).toNat = chunkOut.toNat := by
                        rw [BitVec.toNat_ofInt]; simp [IntKind.bits, Nat.mod_eq_of_lt hch_lt]
                      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hof_nat]; exact hch_le), hof_nat]
                      omega
                    exact hafter_out mem_o (leftBv - BitVec.ofInt IntKind.u64.bits (chunkOut.toNat : Int))
                      chunkOut hsub_nat hlib_o hstk_o hs_o hiw_inv_o htot_in_o htot_out_o hhead_o
                      hnext_in_o havail_in_o hnext_out_o havail_out_o (fun b hne => hmut_ao.2.1 b hne) heff_8_o
                  vc_unfold_to_loop
                  vc_member_write
                  vc_unfold_to_loop
                  vc_branch
                  · intro _
                    have hle_m : (BitVec.ofInt IntKind.u32.bits (-1)).toNat ≤ leftBv.toNat := by
                      rw [bv_u32_neg1_toNat]; bv_omega
                    exact h_refill_out (BitVec.ofInt IntKind.u32.bits (-1)) hle_m
                  · intro _
                    have hle_u32 : leftBv.toNat ≤ 4294967295 := by bv_omega
                    have hcast_nat : (BitVec.ofInt IntKind.u32.bits (leftBv.toNat : Int)).toNat = leftBv.toNat := by
                      rw [BitVec.toNat_ofInt]; simp [IntKind.bits, Nat.mod_eq_of_lt (show leftBv.toNat < 2 ^ 32 by omega)]
                    exact h_refill_out (BitVec.ofInt IntKind.u32.bits (leftBv.toNat : Int)) (by omega)
                · -- `availOutBv ≠ 0`: fall through to `hafter_out`
                  intro _
                  exact hafter_out mem1 leftBv availOutBv rfl hlib_s1 hstream_stk_s1 hs_s1 hiw_inv
                    htot_in_s1 htot_out_s1 hhead_s1 hnext_in_s1 havail_in_s1 hnext_out_s1 havail_out_s1
                    (fun _ _ => rfl) heff_s0_s1
            · exact False.elim (hne0 rfl)
      -- Branch on `if (left == 0 && dest == Z_NULL)`
      vc_unfold_to_loop
      vc_branch
      · intro hleft0_z
        have hleft0_eq : left0Bv.toNat = 0 := by
          have h1 : left0Bv = 0 := by simpa using hleft0_z
          simp [h1]
        rcases hdest_ptr with rfl | ⟨db, doff, rfl⟩
        · vc_unfold_to_loop
          vc_branch
          · intro _
            vc_unfold_to_loop
            rw [StructLayoutOK.fieldLayout?_some (zStreamLayoutOK_of_init h) (by rfl) (fld := "reserved") rfl]
            vc_unfold_to_loop
            vc_bind
            exact hafter_dest_fix (.ptr streamBid (Int64.ofInt ((0 : Int64).toInt + 104)))
              (Or.inr ⟨streamBid, _, rfl⟩) (fun hgt => False.elim (by omega))
        · vc_unfold_to_loop
          vc_branch
          exact hafter_dest_fix (.ptr db doff) (Or.inr ⟨db, doff, rfl⟩) (fun _ => rfl)
      · intro _
        exact hafter_dest_fix dest hdest_ptr (fun _ => rfl)
    -- Finish guard `if` cleanly using a helper for the remaining `destLen == 0 || (*destLen > 0 && dest == 0)` check
    have hcheck_dest :
        (len0Bv.toNat = 0 ∨ (∃ srcB srcOff, source = .ptr srcB srcOff ∧ Readable m source len0Bv.toNat)) →
        vcExprR prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts prog.globalEnv
          { regs := [("left", .undef, zSizeTTy), ("len", .undef, zSizeTTy),
              ("max", .int .u32 (BitVec.ofInt IntKind.u32.bits (-1)), uIntConstTy),
              ("err", .undef, .int .i32),
              ("sourceLen", .ptr slb sloff, zSizeTPtrTy),
              ("source", source, constBytefPtrTy),
              ("destLen", destLen, zSizeTPtrTy),
              ("dest", dest, bytefPtrTy)],
            stack := [("stream", streamBid, zStreamTypedefTy)],
            mem := m1, os := os } [] []
          (.binary .eq (.var "destLen") (.lit 0))
          (fun v2 _ s2 _ _ => vcBranch v2
            (vcBranch (.int .i32 1)
              (vcBranch (.int .i32 1)
                (Uncompress2ZPost prog gEnv m0 os0 m os [dest, destLen, source, .ptr slb sloff]
                  (.int .i32 (BitVec.ofInt IntKind.i32.bits (-2))) s2.exitFn s2.os)
                (vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                  prog.globalEnv (.int .i32)
                  { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                      [dest, destLen, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
                    onBreak := fun _ => False
                    onContinue := fun _ => False
                    onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                      [dest, destLen, source, .ptr slb sloff] rv m' os'
                    onGoto := fun _ _ => False }
                  s2 (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
                      | .block (_ :: _ :: _ :: _ :: _ :: rest) => rest | _ => [])))
              (vcExprR prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts prog.globalEnv s2 [] []
                (.paren (.logAnd (.binary .gt (.deref (.var "destLen")) (.lit 0))
                  (.binary .eq (.var "dest") (.lit 0))))
                (fun v3 _ s3 _ _ => vcBranch v3
                  (vcBranch (.int .i32 1)
                    (Uncompress2ZPost prog gEnv m0 os0 m os [dest, destLen, source, .ptr slb sloff]
                      (.int .i32 (BitVec.ofInt IntKind.i32.bits (-2))) s3.exitFn s3.os)
                    (vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                      prog.globalEnv (.int .i32)
                      { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, destLen, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
                        onBreak := fun _ => False
                        onContinue := fun _ => False
                        onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, destLen, source, .ptr slb sloff] rv m' os'
                        onGoto := fun _ _ => False }
                      s3 (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
                          | .block (_ :: _ :: _ :: _ :: _ :: rest) => rest | _ => [])))
                  (vcBranch (.int .i32 0)
                    (Uncompress2ZPost prog gEnv m0 os0 m os [dest, destLen, source, .ptr slb sloff]
                      (.int .i32 (BitVec.ofInt IntKind.i32.bits (-2))) s3.exitFn s3.os)
                    (vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                      prog.globalEnv (.int .i32)
                      { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, destLen, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
                        onBreak := fun _ => False
                        onContinue := fun _ => False
                        onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, destLen, source, .ptr slb sloff] rv m' os'
                        onGoto := fun _ _ => False }
                      s3 (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
                          | .block (_ :: _ :: _ :: _ :: _ :: rest) => rest | _ => []))))))
            (vcBranch (.int .i32 0)
              (vcBranch (.int .i32 1)
                (Uncompress2ZPost prog gEnv m0 os0 m os [dest, destLen, source, .ptr slb sloff]
                  (.int .i32 (BitVec.ofInt IntKind.i32.bits (-2))) s2.exitFn s2.os)
                (vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                  prog.globalEnv (.int .i32)
                  { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                      [dest, destLen, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
                    onBreak := fun _ => False
                    onContinue := fun _ => False
                    onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                      [dest, destLen, source, .ptr slb sloff] rv m' os'
                    onGoto := fun _ _ => False }
                  s2 (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
                      | .block (_ :: _ :: _ :: _ :: _ :: rest) => rest | _ => [])))
              (vcExprR prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts prog.globalEnv s2 [] []
                (.paren (.logAnd (.binary .gt (.deref (.var "destLen")) (.lit 0))
                  (.binary .eq (.var "dest") (.lit 0))))
                (fun v3 _ s3 _ _ => vcBranch v3
                  (vcBranch (.int .i32 1)
                    (Uncompress2ZPost prog gEnv m0 os0 m os [dest, destLen, source, .ptr slb sloff]
                      (.int .i32 (BitVec.ofInt IntKind.i32.bits (-2))) s3.exitFn s3.os)
                    (vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                      prog.globalEnv (.int .i32)
                      { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, destLen, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
                        onBreak := fun _ => False
                        onContinue := fun _ => False
                        onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, destLen, source, .ptr slb sloff] rv m' os'
                        onGoto := fun _ _ => False }
                      s3 (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
                          | .block (_ :: _ :: _ :: _ :: _ :: rest) => rest | _ => [])))
                  (vcBranch (.int .i32 0)
                    (Uncompress2ZPost prog gEnv m0 os0 m os [dest, destLen, source, .ptr slb sloff]
                      (.int .i32 (BitVec.ofInt IntKind.i32.bits (-2))) s3.exitFn s3.os)
                    (vcStmtListGen true prog Zlib.Spec.zlibPointerConfig (uncompress2ZSpecs hi).toContracts
                      prog.globalEnv (.int .i32)
                      { normal := fun s' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, destLen, source, .ptr slb sloff] .undef (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
                        onBreak := fun _ => False
                        onContinue := fun _ => False
                        onReturn := fun rv m' os' => Uncompress2ZPost prog gEnv m0 os0 m os
                          [dest, destLen, source, .ptr slb sloff] rv m' os'
                        onGoto := fun _ _ => False }
                      s3 (match annotateCStmt cfg uncomprTU_fn_uncompress2_z.body with
                          | .block (_ :: _ :: _ :: _ :: _ :: rest) => rest | _ => []))))))) := by
      intro hsrc_ok'
      have h10 : (1 : BitVec IntKind.i32.bits) ≠ 0 := by decide
      rcases hdstLen_tc with rfl | hdstLen_cell
      · vc_unfold_to_loop
        vc_unfold_to_loop
        simp only [ne_eq, h10, not_false_eq_true, not_true_eq_false, forall_const, false_implies, and_true]
        exact hearly_err _
      · rcases hdstLen_cell with ⟨dlb, dloff, dlblk, rfl, hdl_blk, hdl_perm, hdl_in, hdl_al⟩
        have hdl_ne_s : dlb ≠ streamBid :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hdl_blk) hle_s)
        have hdl_blk1 : m1.blocks dlb = some dlblk := hslot_s.blocks_eq_of_some hdl_blk
        rcases hdst_wr with hbad | ⟨left0, hdl_u64, hdst_ok⟩
        · cases hbad
        obtain ⟨left0Bv, hleft0_nat, hdl_rv⟩ := readVal_u64_of_readU64? prog.tags (ty := zSizeTTy) rfl hdl_u64
        have hdl_rv1 : Sem.readVal prog.tags m1 dlb dloff zSizeTTy = some (.int .u64 left0Bv) := by
          rw [readVal_eq_of_blocks_eq prog.tags (hslot_s.agree dlb (by simpa using hdl_ne_s))]
          exact hdl_rv
        vc_unfold_to_loop
        vc_unfold_to_loop
        simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, forall_const, true_and]
        vc_unfold_to_loop
        vc_unfold_to_loop
        unfold vcReadDerefPlace
        simp only [CTy.unqual]
        refine ⟨by decide, ⟨dlblk, hdl_blk1⟩, (fun _ h => nomatch h), ?_⟩
        rw [hdl_rv1]
        vc_unfold_to_loop
        constructor
        · intro hgt_l
          have hleft_pos : left0Bv.toNat > 0 := by
            cases Nat.eq_zero_or_pos left0Bv.toNat with
            | inl hz => simp [hz] at hgt_l
            | inr hp => exact hp
          rcases hdest_ptr with rfl | ⟨db, doff, rfl⟩
          · vc_unfold_to_loop
            vc_unfold_to_loop
            simp only [ne_eq, h10, not_false_eq_true, not_true_eq_false, forall_const, false_implies, and_true]
            exact hearly_err _
          · vc_unfold_to_loop
            vc_unfold_to_loop
            simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, forall_const, true_and]
            have hwr_d : Writable m (.ptr db doff) left0Bv.toNat := by
              rcases hdst_ok with h0 | hnull | hwr
              · exfalso; omega
              · cases hnull
              · simpa [hleft0_nat] using hwr
            exact hafter_guard dlb dloff dlblk left0Bv rfl hdl_blk hdl_perm hdl_in hdl_al hdl_rv
              hsrc_ok' (Or.inr ⟨db, doff, rfl, hwr_d⟩)
        · intro hle_l
          have hleft0 : left0Bv.toNat = 0 := by
            cases Nat.eq_zero_or_pos left0Bv.toNat with
            | inl hz => exact hz
            | inr hp => exfalso; apply hle_l; simp [hp]; decide
          try simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, forall_const, true_and]
          exact hafter_guard dlb dloff dlblk left0Bv rfl hdl_blk hdl_perm hdl_in hdl_al hdl_rv
            hsrc_ok' (Or.inl hleft0)
    -- Now step `sourceLen == 0 || (*sourceLen > 0 && source == 0)`
    have h10 : (1 : BitVec IntKind.i32.bits) ≠ 0 := by decide
    vc_unfold_to_loop
    simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, forall_const, true_and]
    vc_unfold_to_loop
    vc_unfold_to_loop
    unfold vcReadDerefPlace
    simp only [CTy.unqual]
    refine ⟨by decide, ⟨slblk, hsl_blk1⟩, (fun _ h => nomatch h), ?_⟩
    rw [hsl_rv1]
    vc_unfold_to_loop
    constructor
    · intro hgt_s
      have hlen_pos : len0Bv.toNat > 0 := by
        cases Nat.eq_zero_or_pos len0Bv.toNat with
        | inl hz => simp [hz] at hgt_s
        | inr hp => exact hp
      rcases hsrc_ptr with rfl | ⟨sb, soff, rfl⟩
      · vc_unfold_to_loop
        vc_unfold_to_loop
        simp only [ne_eq, h10, not_false_eq_true, not_true_eq_false, forall_const, false_implies, and_true]
        refine ⟨by decide, hearly_err _⟩
      · vc_unfold_to_loop
        simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, forall_const, true_and]
        have hrd_s : Readable m (.ptr sb soff) len0Bv.toNat := by
          rcases hsrc_ok with h0 | hnull | hrd
          · exfalso; omega
          · cases hnull
          · simpa [hlen0_nat] using hrd
        have hcd := hcheck_dest (Or.inr ⟨sb, soff, rfl, hrd_s⟩)
        vc_unfold_to_loop at hcd
        exact hcd
    · intro hle_s'
      have hlen0_z : len0Bv.toNat = 0 := by
        cases Nat.eq_zero_or_pos len0Bv.toNat with
        | inl hz => exact hz
        | inr hp => exfalso; apply hle_s'; simp [hp]; decide
      try simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, forall_const, true_and]
      have hcd := hcheck_dest (Or.inl hlen0_z)
      vc_unfold_to_loop at hcd
      exact hcd

private noncomputable def uncompress2_z_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      uncomprTU_fn_uncompress2_z
      (Uncompress2ZPre prog gEnv m0 os0) (Uncompress2ZPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (uncompress2ZSpecs hi) uncomprTU_fn_uncompress2_z
    (uncompress2ZAnn prog gEnv m0 os0)
    (Uncompress2ZPre prog gEnv m0 os0) (Uncompress2ZPost prog gEnv m0 os0)
    h.prog_fns_uncompress2_z
    (uncompress2ZAnn_erase prog gEnv m0 os0)
    (fun p hp => by
      simp only [uncomprTU_fn_uncompress2_z, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide)
    (Or.inl (by decide))
    (fun hle hblks ⟨hos, hlib, dest, destLen, source, sourceLen, rv, hargs, hret, heff, hsl, hdl⟩ =>
      ⟨hos, libGlobalsOk_of_blocks_eq hlib hblks, dest, destLen, source, sourceLen, rv,
        hargs, hret, LocalEffect.post_ext hle hblks heff,
        hsl.imp id (fun ⟨v, hv⟩ => ⟨v, by cases sourceLen with | ptr b _ => rw [readU64?_congr_block (hblks b)]; exact hv | _ => cases hv⟩),
        hdl.imp id (fun ⟨v, hv⟩ => ⟨v, by cases destLen with | ptr b _ => rw [readU64?_congr_block (hblks b)]; exact hv | _ => cases hv⟩)⟩)
    (fun hslot ⟨hlib, dest, destLen, source, sourceLen, hargs, hdp, hsp, hsl_tc, hdl_tc,
        hd1, hd2, hd3, hd4, hd5, hd6, hsrc_r, hdst_w⟩ =>
      ⟨hslot.libGlobalsOk hlib, dest, destLen, source, sourceLen, hargs, hdp, hsp,
        hslot.optTypedCell hsl_tc, hslot.optTypedCell hdl_tc,
        hd1, hd2, hd3, hd4, hd5, hd6,
        hsrc_r.imp id (fun ⟨len0, hu, hr⟩ => ⟨len0, readU64?_stackSlotExt hslot hu,
          hr.imp id (fun h2 => h2.imp id hslot.readable)⟩),
        hdst_w.imp id (fun ⟨left0, hu, hw⟩ => ⟨left0, readU64?_stackSlotExt hslot hu,
          hw.imp id (fun h2 => h2.imp id hslot.writable)⟩)⟩)
    (fun hslot hpre_c ⟨_, _, dest, destLen, source, sourceLen, _, hargs, _, heff, _, _⟩ => by
      rcases hpre_c with ⟨_, d0, dl0, s0, sl0, hargs_c, _, _, hsl_tc, hdl_tc, _, _, _, _, _, _, _, hdst_w⟩
      rw [hargs] at hargs_c
      simp only [List.cons.injEq, and_true] at hargs_c
      rcases hargs_c with ⟨rfl, rfl, rfl, rfl⟩
      refine LocalEffect.post_stack heff fun b hb => ⟨touchesBlock_nil b, fun hmb => ?_, id⟩
      rcases hmb with ⟨d0_v, hu_m, hd0_pos, hpb_d⟩ | hpb_dl | hpb_sl
      · rcases hdst_w with hnull | ⟨left0_c, hu_c, hw_c⟩
        · subst hnull; cases hu_m
        · have heq_u : readU64? _ destLen = some left0_c := readU64?_stackSlotExt hslot hu_c
          rw [hu_m] at heq_u; injection heq_u with hdeq; subst hdeq
          rcases hw_c with h0 | hnull | ⟨db, doff, blk, hpeq, hdb_c, _, _⟩
          · omega
          · subst hnull; simp [PtrBlock] at hpb_d
          · subst hpeq; simp only [PtrBlock, Option.some.injEq] at hpb_d; subst hpb_d
            exact hslot.not_mem_of_some hdb_c hb
      · rcases hdl_tc with rfl | ⟨dlb, _, blk, rfl, hdl_c, _, _, _⟩
        · simp [PtrBlock] at hpb_dl
        · simp only [PtrBlock, Option.some.injEq] at hpb_dl; subst hpb_dl
          exact hslot.not_mem_of_some hdl_c hb
      · rcases hsl_tc with rfl | ⟨slb, _, blk, rfl, hsl_c, _, _, _⟩
        · simp [PtrBlock] at hpb_sl
        · simp only [PtrBlock, Option.some.injEq] at hpb_sl; subst hpb_sl
          exact hslot.not_mem_of_some hsl_c hb)
    (fun {m_clean m m_after os os' args rv bs} hslot hpre_c
        ⟨hos, hlib_a, dest, destLen, source, sourceLen, rv_bv, hargs, hret, heff, hsl_a, hdl_a⟩ => by
      rcases hpre_c with ⟨hlib_c, d0, dl0, s0, sl0, hargs_c, _, _, hsl_tc, hdl_tc, _, _, _, _, _, _, _, hdst_w⟩
      rw [hargs] at hargs_c
      simp only [List.cons.injEq, and_true] at hargs_c
      rcases hargs_c with ⟨rfl, rfl, rfl, rfl⟩
      have heff_d := LocalEffect.post_drop hslot heff (fun _ _ hf => hf)
      have heff_c : LocalEffect m_clean (dropBlks m_after bs) os os' []
          (Uncompress2ZMut m_clean dest destLen sourceLen) (fun _ => False) (fun _ => False) := by
        refine heff_d.mono (fun _ _ h => h) (fun _ h => h) (fun b hmb => ?_) (fun _ h => h)
        rcases hmb with ⟨d0_v, hu_m, hd0_pos, hpb_d⟩ | hpb_dl | hpb_sl
        · rcases hdst_w with rfl | ⟨left0_c, hu_c, _⟩
          · cases hu_m
          · have heq := readU64?_stackSlotExt hslot hu_c
            rw [hu_m] at heq; injection heq with hdeq; subst hdeq
            exact Or.inl ⟨d0_v, hu_c, hd0_pos, hpb_d⟩
        · exact Or.inr (Or.inl hpb_dl)
        · exact Or.inr (Or.inr hpb_sl)
      refine ⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a, dest, destLen, source, sourceLen, rv_bv,
        hargs, hret, heff_c, ?_, ?_⟩
      · rcases hsl_a with rfl | ⟨v, hv⟩
        · exact Or.inl rfl
        · rcases hsl_tc with rfl | ⟨slb, sloff, blk, rfl, hsl_c, _, _, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨v, by rw [readU64?_congr_block (dropBlks_blocks_not_mem _ _ (hslot.not_mem_of_some hsl_c))]; exact hv⟩
      · rcases hdl_a with rfl | ⟨v, hv⟩
        · exact Or.inl rfl
        · rcases hdl_tc with rfl | ⟨dlb, dloff, blk, rfl, hdl_c, _, _, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨v, by rw [readU64?_congr_block (dropBlks_blocks_not_mem _ _ (hslot.not_mem_of_some hdl_c))]; exact hv⟩)
    (uncompress2_z_vcFn h hi)

theorem uncompress2_z_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Uncompr.uncompress2_z_contract := by
  let fspec := uncompress2_z_frozenSpec h hi
  refine fspec.spec.to_contractSafe_local h.prog_fns_uncompress2_z rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_uncompress2_z rfl
    (fun p hp => by
      simp only [uncomprTU_fn_uncompress2_z, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    fspec.sym_eq fspec.variadic_eq fspec.retTy_eq (by rw [fspec.paramTys_eq])
    (fun v owned m os args hInv hpre hawt _ _ => by
      obtain ⟨dest, destLen, source, sourceLen, rfl, hvt0, _, hvt2, _⟩ :=
        argsWellTyped_4 (t0 := bytefPtrTy) (t1 := zSizeTPtrTy) (t2 := constBytefPtrTy) (t3 := zSizeTPtrTy) hawt
      rw [fspec.pre_eq]
      rcases hpre with ⟨⟨hsl_tc, hdl_tc⟩, ⟨_, _⟩, ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩, hsrc, hdst⟩
      exact ⟨hInv.toLibGlobalsOk, dest, destLen, source, sourceLen, rfl, hvt0, hvt2, hsl_tc, hdl_tc,
        hd1, hd2, hd3, hd4, hd5, hd6,
        hsrc.imp id (fun ⟨v, hv, hr⟩ => ⟨v, hv, hr.imp id (fun h2 => h2.imp id And.left)⟩),
        hdst.imp id (fun ⟨v, hv, hw⟩ => ⟨v, hv, hw.imp id (fun h2 => h2.imp id And.left)⟩)⟩)
    (fun v owned m os args ret m' os' hInv hpre hawt _ hmodStream hpost => by
      rw [fspec.post_eq] at hpost
      obtain ⟨dest, destLen, source, sourceLen, rfl, _, _, _, _⟩ :=
        argsWellTyped_4 (t0 := bytefPtrTy) (t1 := zSizeTPtrTy) (t2 := constBytefPtrTy) (t3 := zSizeTPtrTy) hawt
      rcases hpost with ⟨hos, _, d0, dl0, s0, sl0, rv, hargs, hret, heff, _, _⟩
      simp only [List.cons.injEq, and_true] at hargs
      rcases hargs with ⟨rfl, rfl, rfl, rfl⟩; subst hret
      rcases hpre with ⟨⟨hsl_tc, hdl_tc⟩, ⟨hsl_own, hdl_own⟩, _, _, hdst⟩
      have hmb_mod : ∀ b, Uncompress2ZMut m dest destLen sourceLen b →
          Zlib.Uncompr.uncompress2_z_contract.modSet prog.tags owned v m [dest, destLen, source, sourceLen] b := by
        intro b hmb
        simp only [Zlib.Uncompr.uncompress2_z_contract, Zlib.Spec.writes]
        rcases hmb with ⟨_, _, _, hpb⟩ | hpb | hpb
        · exact ⟨dest, by simp, hpb⟩
        · exact ⟨destLen, by simp, hpb⟩
        · exact ⟨sourceLen, by simp, hpb⟩
      have hmb_rw : ∀ b, Uncompress2ZMut m dest destLen sourceLen b →
          ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw := by
        intro b hmb
        rcases hmb with ⟨d0, hu, hd0_pos, hpb⟩ | hpb | hpb
        · rcases hdst with rfl | ⟨v0, hu0, hw0⟩
          · cases hu
          · rw [hu] at hu0; injection hu0 with heq; subst heq
            rcases hw0 with h0 | rfl | ⟨⟨db, doff, blk, rfl, hdb, hperm, _⟩, _⟩
            · omega
            · simp [PtrBlock] at hpb
            · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact ⟨blk, hdb, hperm⟩
        · rcases hdl_tc with rfl | ⟨dlb, _, blk, rfl, hdl, hperm, _, _⟩
          · simp [PtrBlock] at hpb
          · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact ⟨blk, hdl, hperm⟩
        · rcases hsl_tc with rfl | ⟨slb, _, blk, rfl, hsl, hperm, _, _⟩
          · simp [PtrBlock] at hpb
          · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact ⟨blk, hsl, hperm⟩
      have hmb_not_owned : ∀ b, Uncompress2ZMut m dest destLen sourceLen b → ¬ owned b := by
        intro b hmb
        rcases hmb with ⟨d0, hu, hd0_pos, hpb⟩ | hpb | hpb
        · rcases hdst with rfl | ⟨v0, hu0, hw0⟩
          · cases hu
          · rw [hu] at hu0; injection hu0 with heq; subst heq
            rcases hw0 with h0 | rfl | ⟨_, hown_d⟩
            · omega
            · simp [PtrBlock] at hpb
            · cases dest with
              | ptr db _ => simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; simpa [DisjointFrom, PtrBlock] using hown_d
              | _ => simp [PtrBlock] at hpb
        · cases destLen with
          | ptr dlb _ => simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; simpa [DisjointFrom, PtrBlock] using hdl_own
          | _ => simp [PtrBlock] at hpb
        · cases sourceLen with
          | ptr slb _ => simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; simpa [DisjointFrom, PtrBlock] using hsl_own
          | _ => simp [PtrBlock] at hpb
      have hmb_not_stream : ∀ b k, (b, k) ∈ v.streams → ¬ Uncompress2ZMut m dest destLen sourceLen b := by
        intro b k hmem hmb
        have hbad := hmodStream b k hmem (hmb_mod b hmb)
        simp [Zlib.Uncompr.uncompress2_z_contract, uncomprTU_fn_uncompress2_z, CTy.unqual] at hbad
        exact absurd hbad.1 (by intro h; cases h)
      refine ⟨.int .i32 rv, by simpa [uncomprTU_fn_uncompress2_z, fnDefSig, CTy.isVoid, CTy.unqual] using
          C99.Proof.castVal_int_self m' .i32 rv,
        [], Uncompress2ZMut m dest destLen sourceLen, (fun _ => False), (fun _ => False), owned, v,
        heff.to_osLocalEffect,
        fun b _ hm => by
          rcases hm with ht | hmb | hf
          · exact False.elim (touchesBlock_nil b ht)
          · exact Or.inr (Or.inr (Or.inl (hmb_mod b hmb)))
          · exact False.elim hf,
        fun _ hf => False.elim hf,
        fun _ h => Or.inl h,
        by simp [Zlib.Uncompr.uncompress2_z_contract],
        localEffect_preserve_zlibInv_same h hInv heff hmb_rw hmb_not_owned hmb_not_stream⟩)

end Zlib.Proof
