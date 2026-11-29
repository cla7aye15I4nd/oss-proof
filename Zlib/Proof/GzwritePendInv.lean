import Zlib.Proof.GzwriteDirStep
import Zlib.Proof.GzwriteCompPendIter

/-! # The pending-output loop invariant and its transfers (`Zlib.Proof.GzwritePendInv`)

`GzPendInvAt mS m os fd ob o1 o2`: `state->fd = fd`, `next_out = ob + o1`, `x.next = ob + o2 ≤ next_out`,
`[0, o1)` inside `ob`, `state->size` / `state->out = ob` / `avail_out` readable (for the reset after the loop),
`errno` intact, the `strerror` buffer off `gz_state`/`errno`, and the frame against the loop-entry `mS`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzPendInvAt (prog : Prog) (os0 : OSState) (gz : BlockId) (mS m : Mem) (os : OSState)
    (fd : BitVec IntKind.i32.bits) (ob : BlockId) (o1 o2 : Nat) : Prop :=
  ∃ (vg vz vx : FieldVals) (w : BitVec IntKind.u32.bits) (ao : Nat) (oblk eblk : Block),
    StructAt prog.tags m gz 0 gzStateSchema true vg ∧ vg "fd" = some (.int .i32 fd) ∧
    vg "size" = some (.int .u32 w) ∧ vg "out" = some (.ptr ob 0) ∧
    StructAt prog.tags m gz 136 zStreamSchema true vz ∧ vz "next_out" = some (.ptr ob (Int64.ofNat o1)) ∧
    vz "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao)) ∧ ao < 2 ^ 32 ∧
    StructAt prog.tags m gz 0 gzFileSchema true vx ∧ vx "next" = some (.ptr ob (Int64.ofNat o2)) ∧ o2 ≤ o1 ∧
    m.blocks ob = some oblk ∧ o1 ≤ oblk.size ∧ ob ≠ gz ∧ ob ≠ os0.errnoBlk ∧ gz ≠ os0.errnoBlk ∧
    os.errnoBlk = os0.errnoBlk ∧ m.blocks os0.errnoBlk = some eblk ∧ eblk.size = 4 ∧ eblk.align = 4 ∧
    eblk.perm = .rw ∧ eblk.kind ≠ .stack ∧
    (∀ old, os.strerrorBlk = some old → old ≠ gz ∧ old ≠ os0.errnoBlk ∧
      ∃ sblk, m.blocks old = some sblk ∧ sblk.kind ≠ .stack) ∧
    (∀ b, b ≠ gz → b ≠ os0.errnoBlk → m.blocks b = mS.blocks b)

/-- The pending-output loop invariant (`LP`). -/
def GzPendInv (prog : Prog) (os0 : OSState) (gz : BlockId) (_flush : BitVec 32) (mS : Mem) (_osS : OSState)
    (m : Mem) (os : OSState) : Prop :=
  ∃ fd ob o1 o2, GzPendInvAt prog os0 gz mS m os fd ob o1 o2

theorem gzPendInvAt_head {prog : Prog} {os0 : OSState} {gz : BlockId} {mS m mA m2 : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ob : BlockId} {o1 o2 : Nat}
    (hI : GzPendInvAt prog os0 gz mS m os fd ob o1 o2)
    (hA : Sem.writeVal m os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some mA)
    (hmut : MemMutRange mA m2 gz 76 80) :
    GzPendInvAt prog os0 gz mS m2 os fd ob o1 o2 := by
  obtain ⟨vg, vz, vx, w, ao, oblk, eblk, hsg, hvfd, hvs, hvo, hsz, hvn, hvao, hao, hsx, hvx, h21, hob, hle, hobg, hobe,
    hne, hos, heb, hes, hea, hep, hek, hold, hfr⟩ := hI
  have hgA : mA.blocks gz = m.blocks gz := writeVal_blocks_ne hA hne
  obtain ⟨eblk', heb', hmeta⟩ := blockMeta_of_writeVal hA heb
  have hsg2 := (hsg.of_blocks_eq hgA).of_memMut_field hmut
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) (by decide) (by decide)
  have hm2 : ∀ b, b ≠ gz → m2.blocks b = mA.blocks b := fun b hb => hmut.2.1 b hb
  refine ⟨vg.clear "again", vz, vx, w, ao, oblk, eblk', hsg2,
    by rw [FieldVals.clear_ne _ (by decide)]; exact hvfd, by rw [FieldVals.clear_ne _ (by decide)]; exact hvs,
    by rw [FieldVals.clear_ne _ (by decide)]; exact hvo,
    (hsz.of_blocks_eq hgA).of_memMut_disjoint hmut (Or.inl (by decide)), hvn, hvao, hao,
    (hsx.of_blocks_eq hgA).of_memMut_disjoint hmut (Or.inr (by decide)), hvx, h21, ?_, hle, hobg, hobe, hne, hos, ?_,
    by rw [hmeta.1]; exact hes, by rw [hmeta.2.1]; exact hea, by rw [hmeta.2.2.1]; exact hep,
    by rw [hmeta.2.2.2.1]; exact hek, ?_, ?_⟩
  · rw [hm2 ob hobg, writeVal_blocks_ne hA hobe]; exact hob
  · rw [hm2 _ (Ne.symm hne)]; exact heb'
  · intro old ho
    obtain ⟨h1, h2, sblk, hsb, hsk⟩ := hold old ho
    exact ⟨h1, h2, sblk, by rw [hm2 old h1, writeVal_blocks_ne hA h2]; exact hsb, hsk⟩
  · intro b hb1 hb2
    rw [hm2 b hb1, writeVal_blocks_ne hA hb2]; exact hfr b hb1 hb2

theorem gzPendInvAt_errnoOnly {prog : Prog} {os0 : OSState} {gz : BlockId} {mS m m' : Mem} {os os' : OSState}
    {fd : BitVec IntKind.i32.bits} {ob : BlockId} {o1 o2 : Nat}
    (hI : GzPendInvAt prog os0 gz mS m os fd ob o1 o2) (hE : ErrnoOnlyPost m os m' os') :
    GzPendInvAt prog os0 gz mS m' os' fd ob o1 o2 := by
  obtain ⟨vg, vz, vx, w, ao, oblk, eblk, hsg, hvfd, hvs, hvo, hsz, hvn, hvao, hao, hsx, hvx, h21, hob, hle, hobg, hobe,
    hne, hos, heb, hes, hea, hep, hek, hold, hfr⟩ := hI
  obtain ⟨rfl, _, hbl, hblk⟩ := hE
  rw [hos] at hbl hblk
  obtain ⟨eblk', e, heb', hwa⟩ := hblk eblk heb
  have hmeta := hwa.1
  have hg : m'.blocks gz = m.blocks gz := hbl gz hne
  refine ⟨vg, vz, vx, w, ao, oblk, eblk', hsg.of_blocks_eq hg, hvfd, hvs, hvo, hsz.of_blocks_eq hg, hvn, hvao, hao,
    hsx.of_blocks_eq hg, hvx, h21, by rw [hbl ob hobe]; exact hob, hle, hobg, hobe, hne, hos, heb',
    by rw [hmeta.1]; exact hes, by rw [hmeta.2.1]; exact hea, by rw [hmeta.2.2.1]; exact hep,
    by rw [hmeta.2.2.2.1]; exact hek, ?_, ?_⟩
  · intro old ho
    obtain ⟨h1, h2, sblk, hsb, hsk⟩ := hold old ho
    exact ⟨h1, h2, sblk, by rw [hbl old h2]; exact hsb, hsk⟩
  · intro b hb1 hb2
    rw [hbl b hb2]; exact hfr b hb1 hb2

theorem gzPendInvAt_store {prog : Prog} {os0 : OSState} {gz : BlockId} {mS m3 m5 : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ob : BlockId} {o1 o2 k : Nat} {vx5 : FieldVals}
    (hI : GzPendInvAt prog os0 gz mS m3 os fd ob o1 o2)
    (hs5 : StructAt prog.tags m5 gz 0 gzFileSchema true vx5) (hv5 : vx5 "next" = some (.ptr ob (Int64.ofNat (o2 + k))))
    (hmut : MemMutRange m3 m5 gz 8 16) (hk : o2 + k ≤ o1) :
    GzPendInvAt prog os0 gz mS m5 os fd ob o1 (o2 + k) := by
  obtain ⟨vg, vz, vx, w, ao, oblk, eblk, hsg, hvfd, hvs, hvo, hsz, hvn, hvao, hao, hsx, hvx, h21, hob, hle, hobg, hobe,
    hne, hos, heb, hes, hea, hep, hek, hold, hfr⟩ := hI
  have hsg5 := hsg.of_memMut_field hmut (by gz_schema_field_tac : gzStateSchema.field? "x" = some _)
    (by decide) (by decide)
  have hbl : ∀ b, b ≠ gz → m5.blocks b = m3.blocks b := fun b hb => hmut.2.1 b hb
  refine ⟨vg.clear "x", vz, vx5, w, ao, oblk, eblk, hsg5,
    by rw [FieldVals.clear_ne _ (by decide)]; exact hvfd, by rw [FieldVals.clear_ne _ (by decide)]; exact hvs,
    by rw [FieldVals.clear_ne _ (by decide)]; exact hvo,
    hsz.of_memMut_disjoint hmut (Or.inl (by decide)), hvn, hvao, hao, hs5, hv5, hk,
    by rw [hbl ob hobg]; exact hob, hle, hobg, hobe, hne, hos, by rw [hbl _ (Ne.symm hne)]; exact heb,
    hes, hea, hep, hek, ?_, ?_⟩
  · intro old ho
    obtain ⟨h1, h2, sblk, hsb, hsk⟩ := hold old ho
    exact ⟨h1, h2, sblk, by rw [hbl old h1]; exact hsb, hsk⟩
  · intro b hb1 hb2
    rw [hbl b hb1]; exact hfr b hb1 hb2

end Zlib.Proof
