import Zlib.Proof.Gzread.Load.VC4

/-! # `gz_load` loop relation and step lemma (`Zlib.Proof.GzreadLoadVC5`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem writeVal_int_writeBytes {m m' : Mem} {b : BlockId} {off : Int64} {blk : Block} {k : IntKind}
    {v : BitVec k.bits} (hb : m.blocks b = some blk)
    (hwr : Sem.writeVal m b off (.int k) (.int k v) = some m') :
    m.writeBytes b off (Mem.encodeInt k v) = some m' := by
  unfold Sem.writeVal at hwr
  simp only [CTy.isConst, hb, CTy.unqual, CTy.intKind?, valAsInt?, bind, Option.bind,
    guard, Pure.pure] at hwr
  dsimp at hwr
  have hal : Mem.isAligned blk off k.align = true := by
    cases hg : Mem.isAligned blk off k.align
    · simp [hg] at hwr
    · rfl
  simp only [hal, ↓reduceIte] at hwr
  have heq : BitVec.ofInt k.bits (if k.signed then v.toInt else (v.toNat : Int)) = v := by
    by_cases hs : k.signed <;> simp [hs]
  simpa [heq] using hwr

theorem memMutRange_of_writeVal_int {m m' : Mem} {b : BlockId} {off : Int64} {blk : Block} {k : IntKind}
    {v : BitVec k.bits} (hb : m.blocks b = some blk)
    (hwr : Sem.writeVal m b off (.int k) (.int k v) = some m') :
    MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + k.bytes) := by
  have hwb := writeVal_int_writeBytes hb hwr
  refine ⟨Nat.le_of_eq (writeBytes_nextBlock hwb).symm, fun x hx => writeBytes_blocks_ne hwb hx, fun blk' hb' => ?_⟩
  rw [hb] at hb'; cases hb'
  refine ⟨_, writeBytes_blocks_eq hb hwb, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i hi => ?_⟩
  simp only [encodeInt_length]
  split
  · omega
  · rfl

/-- Ranges `gz_load` mutates in its loop: the buffer and the `have` cell. -/
abbrev gzLoadMr (bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) :
    List (BlockId × Nat × Nat) :=
  [(bb, bo, bo + len.toNat), (hb, hoff.toInt.toNat, hoff.toInt.toNat + 4)]

/-- Loop relation from the loop-entry memory `m3` to the current one. -/
def GzLoadLoopRel (strict : Bool) (bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64)
    (m3 : Mem) (os3 : OSState) (mc : Mem) (osc : OSState) (hv : BitVec 32) : Prop :=
  OSLocalEffect m3 mc os3 osc (gzLoadMr bb bo len hb hoff) (fun _ => False) (fun _ => False) (fun _ => False) ∧
  osc.strerrorBlk = os3.strerrorBlk ∧
  (strict = true → osc.readBudget.isSome = true) ∧
  (∀ bc, mc.blocks bb = some bc → ∀ i < hv.toNat, ∃ u : UInt8, bc.bytes (bo + i) = .byte u) ∧
  (∀ b3 bc, m3.blocks bb = some b3 → mc.blocks bb = some bc →
    ∀ i, (∃ u : UInt8, b3.bytes i = .byte u) → ∃ u : UInt8, bc.bytes i = .byte u) ∧
  (hv.toNat = 0 → osc.readBudget = os3.readBudget) ∧
  (0 < hv.toNat → ∀ rb, os3.readBudget = some rb → ∃ rb', osc.readBudget = some rb' ∧ rb' < rb) ∧
  (∀ rb, os3.readBudget = some rb → ∃ rb', osc.readBudget = some rb' ∧ rb' ≤ rb)

theorem gzLoadLoopRel_init {strict : Bool} {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId}
    {hoff : Int64} {m3 : Mem} {os3 : OSState} (hstrict : strict = true → os3.readBudget.isSome = true) :
    GzLoadLoopRel strict bb bo len hb hoff m3 os3 m3 os3 0 := by
  refine ⟨OSLocalEffect.refl_mr m3 os3 _, rfl, hstrict, fun _ _ i hi => absurd hi (by simp), fun b3 bc h3 hc i hi => ?_,
    fun _ => rfl, fun h => absurd h (by simp), fun rb h => ⟨rb, h, Nat.le_refl _⟩⟩
  rw [h3] at hc; cases hc; exact hi

theorem int64_ofNat_toInt_toNat {n : Nat} (h : n < 2 ^ 63) : (Int64.ofNat n).toInt.toNat = n := by
  have : (Int64.ofNat n).toInt = (n : Int) := by
    change (BitVec.ofNat 64 n).toInt = (n : Int)
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [this]; rfl

theorem bv64_ofInt_u32_toNat (g : BitVec 32) : (BitVec.ofInt 64 (g.toNat : Int)).toNat = g.toNat := by
  have := g.isLt
  rw [BitVec.toNat_ofInt]; omega

theorem gz_load_ret_eq_ofNat {k : Nat} (hk : k ≤ 2 ^ 30) :
    BitVec.ofInt 32 (BitVec.ofNat 64 k).toInt = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  have h64 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h64, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega

/-- A failed `read` (`-1`) gives a non-positive `ret`; a successful one returns `k` bytes. -/
theorem readPost_ok_of_pos {m m' : Mem} {os os' : OSState} {fd : BitVec 32} {b : BlockId} {off : Int64}
    {cnt : BitVec 64} {v : BitVec 64}
    (hp : ReadPost m os [.int .i32 fd, .ptr b off, .int .u64 cnt] (.int .i64 v) m' os')
    (hpos : 0 < (BitVec.ofInt 32 v.toInt).toInt) :
    ∃ (k : Nat) (bs : List UInt8), k ≤ cnt.toNat ∧ bs.length = k ∧ (∀ rem, os.readBudget = some rem → k ≤ rem) ∧
      v = BitVec.ofNat 64 k ∧ os'.readBudget = os.readBudget.map (· - k) ∧
      (b ≠ os.errnoBlk → ∀ blk, m.blocks b = some blk →
        ∃ blk', m'.blocks b = some blk' ∧ BlockWrittenAt blk blk' off (bs.map MemByte.byte)) := by
  obtain ⟨_, _, _, fd', b', off', cnt', hargs, _, _, _, hres⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨_, ⟨rfl, rfl⟩, hc⟩ := hargs
  have hc' : cnt = cnt' := by cases hc; rfl
  subst hc'
  rcases hres with ⟨hrv, _⟩ | ⟨k, bs, hk, hlen, hkb, hrv, hbud, hwr⟩
  · have : v = BitVec.ofInt 64 (-1) := by cases hrv; rfl
    subst this; exact absurd hpos (by decide)
  · have : v = BitVec.ofNat 64 k := by cases hrv; rfl
    exact ⟨k, bs, by omega, hlen, hkb, this, hbud, hwr⟩

/-- Facts right after `read`, before `*have += ret`. -/
theorem gzLoad_after_read {tags : TypeEnv} {mc m' : Mem} {osc os' : OSState} {fd : BitVec 32} {bb hb : BlockId}
    {off hoff : Int64} {cnt : BitVec 64} {rv : Val} {hv : BitVec 32}
    (hp : ReadPost mc osc [.int .i32 fd, .ptr bb off, .int .u64 cnt] rv m' os')
    (hhbb : hb ≠ bb) (hhbe : hb ≠ osc.errnoBlk)
    (hhv : Sem.readVal tags mc hb hoff (.int .u32) = some (.int .u32 hv))
    (hcell : TypedCell tags mc (.ptr hb hoff) (.int .u32)) :
    Sem.readVal tags m' hb hoff (.int .u32) = some (.int .u32 hv) ∧ TypedCell tags m' (.ptr hb hoff) (.int .u32) ∧
      m'.blocks hb = mc.blocks hb := by
  obtain ⟨_, _, _, fd', b', off', cnt', hargs, hother, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨_, ⟨rfl, rfl⟩, _⟩ := hargs
  have heq := hother hb hhbb hhbe
  refine ⟨by rw [readVal_congr_block_gz tags heq]; exact hhv, ?_, heq⟩
  obtain ⟨b1, o1, blk, hpv, hbm, hrest⟩ := hcell
  cases hpv
  exact ⟨hb, hoff, blk, rfl, heq.trans hbm, hrest⟩

/-- The loop step: `read` of `k > 0` bytes followed by `*have += k`. -/
theorem gzLoadLoopRel_step {strict : Bool} {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId}
    {hoff : Int64} {m3 : Mem} {os3 : OSState} {mc : Mem} {osc : OSState} {hv gv : BitVec 32} {fd : BitVec 32}
    {v : BitVec 64} {m' m'' : Mem} {os' : OSState}
    (hrel : GzLoadLoopRel strict bb bo len hb hoff m3 os3 mc osc hv)
    (hle : hv.toNat ≤ len.toNat) (hgv : gv.toNat = min (len - hv).toNat (2 ^ 30))
    (hbo : bo + len.toNat < 2 ^ 63)
    (hbbe : bb ≠ osc.errnoBlk) (hhbb : hb ≠ bb)
    (hbblk : ∃ blk, mc.blocks bb = some blk) (herr : ∃ eblk, mc.blocks osc.errnoBlk = some eblk)
    (hhbm : (m'.blocks hb).isSome = true)
    (hp : ReadPost mc osc [.int .i32 fd, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
      (.int .i64 v) m' os')
    (hpos : 0 < (BitVec.ofInt 32 v.toInt).toInt)
    (hw : Sem.writeVal m' hb hoff (.int .u32) (.int .u32 (hv + BitVec.ofInt 32 v.toInt)) = some m'') :
    GzLoadLoopRel strict bb bo len hb hoff m3 os3 m'' os' (hv + BitVec.ofInt 32 v.toInt) ∧
      hv.toNat < (hv + BitVec.ofInt 32 v.toInt).toNat ∧ (hv + BitVec.ofInt 32 v.toInt).toNat ≤ len.toNat := by
  obtain ⟨heff, hstr, hst, hconc, hpres, _, hblt, hble⟩ := hrel
  have hsub : (len - hv).toNat = len.toNat - hv.toNat := gz_load_get_toNat hle
  have hcnt : (BitVec.ofInt 64 (gv.toNat : Int)).toNat = gv.toNat := bv64_ofInt_u32_toNat gv
  obtain ⟨k, bs, hkc, hlen, hkb, rfl, hbud, hwr⟩ := readPost_ok_of_pos hp hpos
  have hk30 : k ≤ 2 ^ 30 := by omega
  have hrv : BitVec.ofInt 32 (BitVec.ofNat 64 k).toInt = BitVec.ofNat 32 k := gz_load_ret_eq_ofNat hk30
  have hk0 : 0 < k := by
    have := gz_load_ret_cast_toInt hk30; rw [this] at hpos; omega
  have hkle : hv.toNat + k ≤ len.toNat := by omega
  have hadd : (hv + BitVec.ofNat 32 k).toNat = hv.toNat + k := gz_load_have_add hkle
  rw [hrv] at hw ⊢
  rw [hadd]
  refine ⟨?_, by omega, hkle⟩
  have hbud_some := hp.readBudget_isSome
  -- effect of the read
  obtain ⟨bblk, hbblk⟩ := hbblk
  have hoffnat : (Int64.ofNat (bo + hv.toNat)).toInt.toNat = bo + hv.toNat := int64_ofNat_toInt_toNat (by omega)
  have hstep := OSLocalEffect.of_readPost hp hbbe ⟨bblk, hbblk⟩ herr
  rw [hoffnat, hcnt] at hstep
  have heff2 : OSLocalEffect m3 m' os3 os' (gzLoadMr bb bo len hb hoff) (fun _ => False) (fun _ => False) (fun _ => False) :=
    ((heff.trans hstep).mono
      (fun b i ⟨r, hr, h1, h2, h3⟩ => by
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨r, hr, h1, h2, h3⟩
        · simp only [List.mem_singleton] at hr; subst hr
          exact ⟨(bb, bo, bo + len.toNat), .head _, h1, by dsimp only at h2 ⊢; omega, by dsimp only at h3 ⊢; omega⟩)
      (fun b ⟨r, hr, h1⟩ => by
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨r, hr, h1⟩
        · simp only [List.mem_singleton] at hr; subst hr; exact ⟨(bb, bo, bo + len.toNat), .head _, h1⟩)
      (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact h)
      (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h)).congr_freed
      (fun _ => ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h, fun h => h.elim⟩)
  -- effect of the `*have` store
  obtain ⟨hblk', hhb'⟩ := Option.isSome_iff_exists.mp hhbm
  have hmut := memMutRange_of_writeVal_int hhb' hw
  have heff3 := OSLocalEffect.step_range_mem heff2 hmut (by simp [hhb']) (.tail _ (.head _)) (Nat.le_refl _)
    (Nat.le_refl _)
  have hbb'' : m''.blocks bb = m'.blocks bb := hmut.2.1 bb (Ne.symm hhbb)
  have hstr' : os'.strerrorBlk = osc.strerrorBlk := hp.2.2.1
  obtain ⟨bblk', hbblk', hwa⟩ := hwr hbbe bblk hbblk
  have hwbytes : ∀ i, bblk'.bytes i = if bo + hv.toNat ≤ i ∧ i < bo + hv.toNat + k then
      ((bs.map MemByte.byte)[i - (bo + hv.toNat)]?.getD .undef) else bblk.bytes i := fun i => by
    have := hwa.2 i; rw [hoffnat] at this; simpa [hlen] using this
  have hbsconc : ∀ j < k, ∃ u : UInt8, (bs.map MemByte.byte)[j]?.getD .undef = .byte u := fun j hj => by
    have hj' : j < bs.length := by omega
    exact ⟨bs[j], by simp [List.getElem?_map, List.getElem?_eq_getElem hj']⟩
  refine ⟨heff3, hstr'.trans hstr, fun hs => hbud_some (hst hs), fun bc hbc i hi => ?_, fun b3 bc h3 hc i hi => ?_,
    fun h0 => absurd h0 (by omega), fun _ rb hrb => ?_, fun rb hrb => ?_⟩
  · rw [hbb'', hbblk'] at hbc; cases hbc
    rw [hwbytes]
    split
    · rename_i hin; exact hbsconc _ (by omega)
    · exact hconc bblk hbblk i (by omega)
  · rw [hbb'', hbblk'] at hc; cases hc
    rw [hwbytes]
    split
    · rename_i hin; exact hbsconc _ (by omega)
    · exact hpres b3 bblk h3 hbblk i hi
  · obtain ⟨rbc, hrbc, hle'⟩ := hble rb hrb
    have := hkb rbc hrbc
    exact ⟨rbc - k, by rw [hbud, hrbc]; rfl, by omega⟩
  · obtain ⟨rbc, hrbc, hle'⟩ := hble rb hrb
    exact ⟨rbc - k, by rw [hbud, hrbc]; rfl, by omega⟩

end Zlib.Proof
