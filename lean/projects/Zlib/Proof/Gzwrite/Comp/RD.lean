import Zlib.Proof.Gzwrite.Zero.Help
import Zlib.Proof.Gzwrite.InvRestore

/-! # The readable-input clause of the compressed loop (`Zlib.Proof.GzwriteCompRD`)

`GzwRD`: `[next_in, next_in + avail_in)` is readable and lies outside `gz_state`, `errno`, the output buffer and
the deflate state (what `deflate`'s pre asks for). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwRD (prog : Prog) (os0 : OSState) (gz : BlockId) (m : Mem) (gw : GzWitness) : Prop :=
  (∃ nI aI, readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI ∧
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some aI) ∧
  ∀ nI aI, readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI →
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some aI →
    aI = 0 ∨ (Readable m nI aI ∧ DisjointFrom nI (fun b => b = gz ∨ b = os0.errnoBlk ∨ gw.out? = some b ∨
      b ∈ GzWitness.streamOwnedList gw.stream? ∨ gw.msg? = some b))

/-- From the write-mode input clause of the invariant (input inside `state->in`). -/
theorem gzw_rd_of_inv {prog : Prog} {tP cX : Bool} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem}
    {gw : GzWitness} {sz : Nat}
    (hinv : GzStateInvBase tP cX true prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList) :
    GzwRD prog os0 gw.gzBid m gw := by
  obtain ⟨ib, blk, nI0, a0, hinw, _, hblk, hbsz, hni, hav, hcl⟩ := gzw_inClause_of_inv hinv hmode hsz hpos
  refine ⟨⟨nI0, a0, hni, hav⟩, fun nI aI h1 h2 => ?_⟩
  rw [hni] at h1; cases h1
  rw [hav] at h2; cases h2
  rcases hcl with ⟨h0, _⟩ | ⟨o, hnI, hoa, hby⟩
  · exact Or.inl h0
  · right
    have hblt := block_size_lt_2_63 blk
    have ho : (Int64.ofNat o).toInt = (o : Int) := gzw_int64_ofNat_toInt (by omega)
    have hnd := hinv.1
    refine ⟨⟨ib, Int64.ofNat o, blk, hnI, hblk, ?_, fun i hi => ?_⟩, fun b hb hbad => ?_⟩
    · simp only [Mem.inBounds, ho, Bool.and_eq_true, decide_eq_true_eq]; omega
    · rw [ho]; simpa using hby i hi
    · rw [hnI] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      have hown : ib ∈ gw.ownedList := by simp [GzWitness.ownedList, hinw]
      rcases hbad with e | e | e | e | e
      · exact gzw_ne_in hnd hinw (b := gw.gzBid) (by simp [GzWitness.ownedList]) e.symm
      · exact (hfresh _ hown).2 e
      · exact gzw_ne_in hnd hinw (b := ib) (by simp [GzWitness.ownedList, e]) rfl
      · exact gzw_ne_in hnd hinw (b := ib) (by simp only [GzWitness.ownedList, List.mem_cons, List.mem_append, e, or_true]) rfl
      · exact gzw_ne_in hnd hinw (b := ib) (by simp [GzWitness.ownedList, e]) rfl

/-- From `gz_comp`'s pre (allocated buffers). -/
theorem gzw_rd_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {flush : BitVec 32} {sz : Nat}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ gwP, gwP.gzBid = gw.gzBid ∧ GzWriteStepPreCore false prog gEnv m0 os0 m os gwP ∧ GzwRD prog os0 gw.gzBid m gwP := by
  obtain ⟨gwP, flP, hargsP, hpP, _, _, hcase⟩ := hpre
  have hgP : gwP.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
  rw [hgP] at hcase
  rcases hcase with h0 | ⟨sz', nextIn, availIn, hs', _, hni, hai, hrd, hdj⟩
  · rw [hsz] at h0; cases h0; omega
  refine ⟨gwP, hgP, hpP, ⟨nextIn, availIn, hni, hai⟩, fun nI aI h1 h2 => ?_⟩
  · rw [hni] at h1; cases h1
    rw [hai] at h2; cases h2
    rcases hrd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, fun b hb hbad => hdj b hb ?_⟩
      have heq := hpP.1.2.2.errnoBlkEq
      rcases hbad with e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inr (Or.inl (e.trans heq.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
      · exact Or.inr (Or.inr (Or.inl e))

theorem gzw_rd_transfer {prog : Prog} {os0 : OSState} {gz : BlockId} {m m' : Mem} {gw : GzWitness}
    (H : GzwRD prog os0 gz m gw)
    (hni : readField? prog.tags m' (.ptr gz 136) "z_stream_s" "next_in" = readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in")
    (hai : readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" =
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in")
    (hfr : ∀ b, (m.blocks b).isSome = true → b ≠ gz → b ≠ os0.errnoBlk → gw.out? ≠ some b →
      b ∉ GzWitness.streamOwnedList gw.stream? → m'.blocks b = m.blocks b) :
    GzwRD prog os0 gz m' gw := by
  refine ⟨by rw [hni, hai]; exact H.1, fun nI aI h1 h2 => ?_⟩
  rw [hni] at h1; rw [hai] at h2
  rcases H.2 nI aI h1 h2 with h | ⟨hr, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨?_, hd⟩
    obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := hr
    have hbad := hd b (by rw [hp]; rfl)
    refine ⟨b, off, blk, hp, ?_, hin, hby⟩
    rw [hfr b (by rw [hb]; rfl) (fun e => hbad (Or.inl e)) (fun e => hbad (Or.inr (Or.inl e)))
      (fun e => hbad (Or.inr (Or.inr (Or.inl e)))) (fun e => hbad (Or.inr (Or.inr (Or.inr (Or.inl e)))))]
    exact hb

/-- The input range is off the current `strerror` buffer (freed by the next `strerror` call). -/
def GzwRDS (prog : Prog) (gz : BlockId) (m : Mem) (os : OSState) : Prop :=
  ∀ nI aI, readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI →
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some aI →
    aI = 0 ∨ ∀ b, PtrBlock nI = some b → os.strerrorBlk ≠ some b

theorem gzw_rds_transfer {prog : Prog} {gz : BlockId} {m m' : Mem} {os : OSState}
    (H : GzwRDS prog gz m os)
    (hni : readField? prog.tags m' (.ptr gz 136) "z_stream_s" "next_in" = readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in")
    (hai : readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" =
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in") :
    GzwRDS prog gz m' os := fun nI aI h1 h2 => H nI aI (hni ▸ h1) (hai ▸ h2)

theorem gzw_rds_of_inv {prog : Prog} {tP cX : Bool} {gEnv : Env} {m0 : Mem} {m : Mem} {os : OSState}
    {gw : GzWitness} {sz : Nat}
    (hinv : GzStateInvBase tP cX true prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hsv : OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList)) :
    GzwRDS prog gw.gzBid m os := by
  obtain ⟨ib, blk, nI0, a0, hinw, _, _, _, hni, hav, hcl⟩ := gzw_inClause_of_inv hinv hmode hsz hpos
  intro nI aI h1 h2
  rw [hni] at h1; cases h1
  rw [hav] at h2; cases h2
  rcases hcl with ⟨h0, _⟩ | ⟨o, hnI, _, _⟩
  · exact Or.inl h0
  · right; intro b hb hs
    rw [hnI] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    exact (hsv _ hs).1 (by simp [GzWitness.ownedList, hinw])

theorem gzw_rds_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {flush : BitVec 32} {sz : Nat}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    GzwRDS prog gw.gzBid m os := by
  obtain ⟨gwP, flP, hargsP, hpP, _, _, hcase⟩ := hpre
  have hgP : gwP.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
  intro nI aI h1 h2
  rw [hgP] at hcase
  rcases hcase with h0 | ⟨sz', nextIn, availIn, hs', _, hni, hai, hrd, hdj⟩
  · rw [hsz] at h0; cases h0; omega
  · rw [hni] at h1; cases h1
    rw [hai] at h2; cases h2
    rcases hrd with h | _
    · exact Or.inl h
    · exact Or.inr fun b hb hs => hdj b hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))

end Zlib.Proof
