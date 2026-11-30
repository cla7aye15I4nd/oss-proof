import Zlib.Proof.Gzread.Load.Post11

/-! # `gz_load` obligation `eof` (`Zlib.Proof.GzreadLoadPost12`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- A `read` that left the buffer block unchanged only changed `errno` and the read budget. -/
theorem OSLocalEffect.of_readPost_keep {m m' : Mem} {os os' : OSState} {fd : BitVec 32} {b : BlockId} {off : Int64}
    {cnt : BitVec 64} {rv : Val}
    (hp : ReadPost m os [.int .i32 fd, .ptr b off, .int .u64 cnt] rv m' os')
    (hkeep : m'.blocks b = m.blocks b) (herr : ∃ eblk, m.blocks os.errnoBlk = some eblk) (hbe : b ≠ os.errnoBlk) :
    OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hbud := hp.readBudget_isSome
  obtain ⟨hle, hose, hoss, fd1, b1, off1, cnt1, hargs, hother, herrw, _, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨_, ⟨rfl, rfl⟩, _⟩ := hargs
  have hsame : ∀ x, x ≠ os.errnoBlk → m'.blocks x = m.blocks x := fun x hx => by
    by_cases hxb : x = b
    · subst hxb; exact hkeep
    · exact hother x hxb hx
  obtain ⟨eblk0, he0⟩ := herr
  obtain ⟨eblk', ev, he', hmeta, hby⟩ := herrw eblk0 he0
  refine ⟨hle, hose, hbud, Or.inl hoss, fun x _ _ _ _ hne _ => hsame x hne, fun x _ _ _ htm _ _ => ?_,
    fun eblk he _ _ => by rw [he0] at he; cases he; exact ⟨eblk', he', hmeta, fun _ _ _ i hi => by rw [hby i hi]; exact GzlibCore.encodeInt_i32_getD_byte _ hi⟩, fun _ hf => hf.elim,
    fun x blk hx hx' => ?_, fun x blk hx hx' => ?_⟩
  · exfalso; rcases htm with ⟨_, h, _⟩ | h
    · cases h
    · exact h
  · exfalso
    by_cases hxe : x = os.errnoBlk
    · subst hxe; rw [he'] at hx'; cases hx'
    · rw [hsame x hxe, hx] at hx'; cases hx'
  · exfalso
    by_cases hxe : x = os.errnoBlk
    · subst hxe; rw [he0] at hx; cases hx
    · rw [hsame x hxe, hx] at hx'; cases hx'

theorem bytes_of_written_nil {off : Int64} {blk blk' : Block}
    (h : ∀ i, blk'.bytes i = if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + (List.map MemByte.byte ([] : List UInt8)).length
      then (List.map MemByte.byte ([] : List UInt8))[i - off.toInt.toNat]?.getD .undef else blk.bytes i) :
    ∀ i, blk'.bytes i = blk.bytes i := by
  intro i
  rw [h i]
  split
  · rename_i hc; simp at hc; omega
  · rfl

/-- `read` returning 0 bytes. -/
theorem readPost_zero {m m' : Mem} {os os' : OSState} {fd : BitVec 32} {b : BlockId} {off : Int64}
    {g : BitVec 32} {v : BitVec 64}
    (hp : ReadPost m os [.int .i32 fd, .ptr b off, .int .u64 (BitVec.ofInt 64 (g.toNat : Int))] (.int .i64 v) m' os')
    (hg : g.toNat ≤ 2 ^ 30) (h0 : (BitVec.ofInt 32 v.toInt).toInt = 0) (hbe : b ≠ os.errnoBlk) :
    os'.readBudget = os.readBudget ∧ (∀ blk, m.blocks b = some blk → m'.blocks b = some blk) := by
  obtain ⟨_, _, _, fd1, b1, off1, cnt1, hargs, _, _, _, hres⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨_, ⟨rfl, rfl⟩, hc⟩ := hargs
  have hc' : BitVec.ofInt 64 (g.toNat : Int) = cnt1 := by cases hc; rfl
  subst hc'
  rcases hres with ⟨hrv, hbud, hkeep⟩ | ⟨k, bs, hk, hlen, _, hrv, hbud, hwr⟩
  · have : v = BitVec.ofInt 64 (-1) := by cases hrv; rfl
    subst this; exact absurd h0 (by decide)
  · have hv : v = BitVec.ofNat 64 k := by cases hrv; rfl
    subst hv
    have hk30 : k ≤ 2 ^ 30 := by have := bv64_ofInt_u32_toNat g; omega
    have := gz_load_ret_cast_toInt hk30
    rw [this] at h0
    have hk0 : k = 0 := by omega
    subst hk0
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hbs
    refine ⟨by rw [hbud]; cases os.readBudget <;> rfl, fun blk hblk => ?_⟩
    obtain ⟨blk', hb', hwa⟩ := hwr hbe blk hblk
    rw [hb', block_eq_of_meta_bytes hwa.1 (bytes_of_written_nil hwa.2)]

end Zlib.Proof
