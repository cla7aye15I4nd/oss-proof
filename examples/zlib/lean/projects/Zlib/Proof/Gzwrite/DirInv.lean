import Zlib.Proof.Gzwrite.Comp.DirIter

/-! # The direct-mode loop invariant and its transfers (`Zlib.Proof.GzwriteDirInv`)

`GzDirInvAt m1 m os fd ib xo a`: at the head of `while (strm->avail_in)`, `state->fd = fd`,
`strm->next_in = ib + xo`, `strm->avail_in = a`, `[xo, xo + a)` inside `ib`, the `errno` block intact,
the `strerror` buffer (if any) off the stack and away from `gz_state` / `errno`, and every block other than
`gz_state` and `errno` as at loop entry `m1`.  Transfers: `errno = 0; state->again = 0;` (`gzDirInvAt_head`),
the `write` call (`gzDirInvAt_errnoOnly`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem encodeInt_i32_getD_concrete_w (v : BitVec IntKind.i32.bits) {i : Nat} (hi : i < 4) :
    ∃ u : UInt8, (Mem.encodeInt .i32 v)[i]?.getD .undef = .byte u := by
  refine ⟨UInt8.ofNat ((v.toNat >>> (8 * i)) % 256), ?_⟩
  have hlen : i < (Mem.encodeInt .i32 v).length := by rw [encodeInt_length]; exact hi
  rw [List.getElem?_eq_getElem hlen]
  simp [Mem.encodeInt]

/-- A 4-byte, 4-aligned block whose first four bytes are concrete reads as an `int` at offset 0. -/
theorem readVal_i32_off0_of_concrete_w (tags : TypeEnv) {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hsz : blk.size = 4) (hal : blk.align = 4)
    (hconcr : ∀ i < 4, ∃ u : UInt8, blk.bytes i = .byte u) :
    ∃ e : BitVec 32, Sem.readVal tags m b 0 (.int .i32) = some (.int .i32 e) := by
  have hal' : Mem.isAligned blk 0 IntKind.i32.align = true := by
    have h0 := blk.baseAligned; rw [hal] at h0
    have h4 : IntKind.i32.align = 4 := rfl
    rw [h4]; simp [Mem.isAligned, h0]
  have h4b : IntKind.i32.bytes = 4 := rfl
  have hin : Mem.inBounds blk 0 IntKind.i32.bytes = true := by
    rw [h4b]; simp [Mem.inBounds, hsz]
  exact readVal_int_of_bytes tags hb hal' hin (fun i hi => by
    simpa using hconcr i (h4b ▸ hi))

/-- After any `ErrnoOnlyPost`/`ReadPost`-style update that leaves the `errno` block holding an
`encodeInt .i32` image, `errno` is readable. -/
theorem readVal_errno_of_encoded_w (tags : TypeEnv) {m : Mem} {b : BlockId} {blk : Block} {v : BitVec IntKind.i32.bits}
    (hb : m.blocks b = some blk) (hsz : blk.size = 4) (hal : blk.align = 4)
    (henc : ∀ i < 4, blk.bytes i = (Mem.encodeInt .i32 v)[i]?.getD .undef) :
    ∃ e : BitVec 32, Sem.readVal tags m b 0 (.int .i32) = some (.int .i32 e) :=
  readVal_i32_off0_of_concrete_w tags hb hsz hal fun i hi => by
    rw [henc i hi]; exact encodeInt_i32_getD_concrete_w v hi


def GzDirInvAt (prog : Prog) (os0 : OSState) (gz : BlockId) (m1 m : Mem) (os : OSState)
    (fd : BitVec IntKind.i32.bits) (ib : BlockId) (xo a : Nat) : Prop :=
  ∃ (vg vz : FieldVals) (iblk eblk : Block),
    StructAt prog.tags m gz 0 gzStateSchema true vg ∧ vg "fd" = some (.int .i32 fd) ∧
    StructAt prog.tags m gz 136 zStreamSchema true vz ∧ vz "next_in" = some (.ptr ib (Int64.ofNat xo)) ∧
    vz "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 ∧
    m.blocks ib = some iblk ∧ xo + a ≤ iblk.size ∧ ib ≠ gz ∧ ib ≠ os0.errnoBlk ∧ gz ≠ os0.errnoBlk ∧
    os.errnoBlk = os0.errnoBlk ∧ m.blocks os0.errnoBlk = some eblk ∧ eblk.size = 4 ∧ eblk.align = 4 ∧
    eblk.perm = .rw ∧ eblk.kind ≠ .stack ∧
    (∀ old, os.strerrorBlk = some old → old ≠ gz ∧ old ≠ os0.errnoBlk ∧
      ∃ sblk, m.blocks old = some sblk ∧ sblk.kind ≠ .stack) ∧
    (∀ b, b ≠ gz → b ≠ os0.errnoBlk → m.blocks b = m1.blocks b) ∧
    m1.nextBlock ≤ m.nextBlock ∧
    (∀ blk1, m1.blocks gz = some blk1 → ∃ blk, m.blocks gz = some blk ∧ BlockMetaEq blk1 blk ∧
      ∀ i, ¬ (76 ≤ i ∧ i < 80) → ¬ (136 ≤ i ∧ i < 152) → blk.bytes i = blk1.bytes i) ∧
    (∀ blk1, m1.blocks os0.errnoBlk = some blk1 → ∃ blk, m.blocks os0.errnoBlk = some blk ∧ BlockMetaEq blk1 blk ∧
      (BytesConcrete blk1 4 → BytesConcrete blk 4)) ∧
    (∃ v, readIntField? prog.tags m (.ptr gz 0) "gz_state" "again" = some v) ∧
    (∃ xo1 a1, readField? prog.tags m1 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat xo1)) ∧
      readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some a1 ∧ xo + a = xo1 + a1 ∧ a ≤ a1)

/-- The direct-loop invariant (`LD`). -/
def GzDirInv (prog : Prog) (os0 : OSState) (gz : BlockId) (_flush : BitVec 32) (m1 : Mem) (os1 : OSState)
    (m : Mem) (os : OSState) : Prop :=
  ∃ fd ib xo a, GzDirInvAt prog os0 gz m1 m os fd ib xo a ∧ os = os1

theorem StructAt.weaken_empty {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {schema : StructSchema}
    {reqRW : Bool} {vals : FieldVals} (hs : StructAt tags m b off schema reqRW vals) :
    StructAt tags m b off schema reqRW FieldVals.empty :=
  ⟨hs.layoutOK, hs.cell, fun _ _ _ hv => by cases hv⟩

theorem blockMeta_of_writeVal {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy} {v : Val} {blk : Block}
    (h : Sem.writeVal m b off ty v = some m') (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' := by
  obtain ⟨bs, hw⟩ := writeVal_writeBytes h
  obtain ⟨_, _, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hw
  rw [hb] at hb0; cases hb0
  exact ⟨blk', hb', hwa.1⟩


theorem gzwDir_writeVal_int_writeBytes {m m' : Mem} {b : BlockId} {off : Int64} {blk : Block} {k : IntKind}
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

theorem gzwDir_concrete_of_writeVal_i32 {m m' : Mem} {b : BlockId} {blk blk' : Block} {v : BitVec 32}
    (hb : m.blocks b = some blk) (hwr : Sem.writeVal m b 0 (.int .i32) (.int .i32 v) = some m')
    (hb' : m'.blocks b = some blk') : BytesConcrete blk' 4 := by
  have hwb := gzwDir_writeVal_int_writeBytes (k := .i32) hb hwr
  obtain ⟨_, _, _, _, b1, _, _, _, hb1, hwa⟩ := writeBytes_spec hwb
  rw [hb'] at hb1; cases hb1
  exact hwa.concrete_i32

theorem gzDirInvAt_head {prog : Prog} {os0 : OSState} {gz : BlockId} {m1 m mA m2 : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ib : BlockId} {xo a : Nat}
    (hI : GzDirInvAt prog os0 gz m1 m os fd ib xo a)
    (hA : Sem.writeVal m os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some mA)
    (hmut : MemMutRange mA m2 gz 76 80) {v0 : Int}
    (hag2 : readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "again" = some v0) :
    GzDirInvAt prog os0 gz m1 m2 os fd ib xo a := by
  obtain ⟨vg, vz, iblk, eblk, hsg, hvfd, hsz, hvn, hva, halt, hib, hle, hibg, hibe, hne, hos, heb, hes, hea, hep,
    hek, hold, hfr, hnb, hgzF, herrF, _, hrel⟩ := hI
  have hgA : mA.blocks gz = m.blocks gz := writeVal_blocks_ne hA hne
  obtain ⟨eblk', heb', hmeta⟩ := blockMeta_of_writeVal hA heb
  have hsg2 := (hsg.of_blocks_eq hgA).of_memMut_field hmut
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) (by decide) (by decide)
  have hsz2 := (hsz.of_blocks_eq hgA).of_memMut_disjoint hmut (Or.inl (by decide))
  have hm2 : ∀ b, b ≠ gz → m2.blocks b = mA.blocks b := fun b hb => hmut.2.1 b hb
  refine ⟨vg.clear "again", vz, iblk, eblk', hsg2, by rw [FieldVals.clear_ne _ (by decide)]; exact hvfd, hsz2, hvn, hva,
    halt, ?_, hle, hibg, hibe, hne, hos, ?_, by rw [hmeta.1]; exact hes, by rw [hmeta.2.1]; exact hea,
    by rw [hmeta.2.2.1]; exact hep, by rw [hmeta.2.2.2.1]; exact hek, ?_, ?_,
    Nat.le_trans hnb (Nat.le_trans (Nat.le_of_eq (writeVal_nextBlock hA).symm) hmut.1), ?_, ?_, ⟨v0, hag2⟩, hrel⟩
  · rw [hm2 ib hibg, writeVal_blocks_ne hA hibe]; exact hib
  · rw [hm2 _ (Ne.symm hne)]; exact heb'
  · intro old ho
    obtain ⟨h1, h2, sblk, hsb, hsk⟩ := hold old ho
    exact ⟨h1, h2, sblk, by rw [hm2 old h1, writeVal_blocks_ne hA h2]; exact hsb, hsk⟩
  · intro b hb1 hb2
    rw [hm2 b hb1, writeVal_blocks_ne hA hb2]; exact hfr b hb1 hb2
  · intro blk1 hb1
    obtain ⟨blk, hb, hme, hby⟩ := hgzF blk1 hb1
    obtain ⟨blk2, hb2, hme2, hby2⟩ := hmut.2.2 blk (by rw [hgA]; exact hb)
    exact ⟨blk2, hb2, hme.trans hme2, fun i h1 h2 => by rw [hby2 i (by omega), hby i h1 h2]⟩
  · intro blk1 hb1
    obtain ⟨blk, hb, hme, _⟩ := herrF blk1 hb1
    rw [heb] at hb; cases hb
    exact ⟨eblk', by rw [hm2 _ (Ne.symm hne)]; exact heb', hme.trans hmeta,
      fun _ => gzwDir_concrete_of_writeVal_i32 heb hA heb'⟩

theorem gzDirInvAt_errnoOnly {prog : Prog} {os0 : OSState} {gz : BlockId} {m1 m m' : Mem} {os os' : OSState}
    {fd : BitVec IntKind.i32.bits} {ib : BlockId} {xo a : Nat}
    (hI : GzDirInvAt prog os0 gz m1 m os fd ib xo a) (hE : ErrnoOnlyPost m os m' os') :
    GzDirInvAt prog os0 gz m1 m' os' fd ib xo a := by
  obtain ⟨vg, vz, iblk, eblk, hsg, hvfd, hsz, hvn, hva, halt, hib, hle, hibg, hibe, hne, hos, heb, hes, hea, hep,
    hek, hold, hfr, hnb, hgzF, herrF, ⟨v0, hag⟩, hrel⟩ := hI
  obtain ⟨rfl, hnbE, hbl, hblk⟩ := hE
  rw [hos] at hbl hblk
  obtain ⟨eblk', e, heb', hwa⟩ := hblk eblk heb
  have hmeta := hwa.1
  have hg : m'.blocks gz = m.blocks gz := hbl gz hne
  refine ⟨vg, vz, iblk, eblk', hsg.of_blocks_eq hg, hvfd, hsz.of_blocks_eq hg, hvn, hva, halt,
    by rw [hbl ib hibe]; exact hib, hle, hibg, hibe, hne, hos, heb', by rw [hmeta.1]; exact hes,
    by rw [hmeta.2.1]; exact hea, by rw [hmeta.2.2.1]; exact hep, by rw [hmeta.2.2.2.1]; exact hek, ?_, ?_,
    Nat.le_trans hnb hnbE, fun blk1 hb1 => by rw [hg]; exact hgzF blk1 hb1, fun blk1 hb1 => ?_,
    ⟨v0, by rw [readIntField?_congr_block prog.tags hg]; exact hag⟩, hrel⟩
  · intro old ho
    obtain ⟨h1, h2, sblk, hsb, hsk⟩ := hold old ho
    exact ⟨h1, h2, sblk, by rw [hbl old h2]; exact hsb, hsk⟩
  · intro b hb1 hb2
    rw [hbl b hb2]; exact hfr b hb1 hb2
  · obtain ⟨blk, hb, hme, _⟩ := herrF blk1 hb1
    rw [heb] at hb; cases hb
    exact ⟨eblk', heb', hme.trans hmeta, fun _ => hwa.concrete_i32⟩

end Zlib.Proof
