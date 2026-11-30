import Zlib.Proof.Gzwrite.Wr.LargeA
import Zlib.Proof.Gzread.StrmLayout

/-! # A store into `state->strm.{next_in, avail_in}` as a write step (`Zlib.Proof.GzwriteWrStore`)

`gzww_strm_store`: a frozen step `m → m1` followed by a byte-range update of the `gz_state` block inside
`[136, 152)` (the `next_in` / `avail_in` words) is a frozen step `m → m2` for any `checkWriteIn` flag `c'` whose
clause holds at `m2` (`c' = false`: no obligation).  Also returns the unchanged `gz_state` / `gzFile_s` / later
`z_stream_s` fields. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

theorem gzww_in_field {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ ib blk, gw.in? = some ib ∧ m.blocks ib = some blk ∧ 2 * sz ≤ blk.size ∧
      readField? tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨_, _, inBid, inBlk, hinw, hin_m, _, _, hin_sz, _, hin_f, _⟩ := hwrite ⟨hpos, rfl⟩
  exact ⟨inBid, inBlk, hinw, hin_m, hin_sz, hin_f⟩

theorem gzww_pre_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {c : Bool}
    {m : Mem} {os : OSState} {gw : GzWitness} {m' : Mem} {os' : OSState} {gw' : GzWitness}
    (P : GzWriteStepPostCore c prog gEnv m0 os0 m os gw m' os' gw') :
    GzWriteStepPreCore c prog gEnv m0 os0 m' os' gw' := by
  obtain ⟨L, _, _, _, _, inv, mo, fr, _, sv, _, _, _, _, ms⟩ := P
  exact ⟨L, inv, mo, fr, sv, ms⟩

theorem gzww_strm_store {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {c c' : Bool} {m m1 m2 : Mem} {os os1 : OSState} {gA gB : GzWitness} {sz : Nat} {lo hi : Nat}
    (F : FrozenGzWriteStepPostCore c prog gEnv m0 os0 m os gA m1 os1 gB)
    (hsz : readNatField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmut : MemMutRange m1 m2 gB.gzBid lo hi) (hlo : 136 ≤ lo) (hhi : hi ≤ 152)
    (hcl : c' = true → ∀ ib blk, gB.in? = some ib → m1.blocks ib = some blk →
      ∃ nextIn availIn,
        readField? prog.tags m2 (.ptr gB.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m2 (.ptr gB.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
         (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
           ∀ j < availIn, ∃ u : UInt8, blk.bytes (o + j) = .byte u))) :
    FrozenGzWriteStepPostCore c' prog gEnv m0 os0 m os gA m2 os1 gB ∧
    (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" fld) ∧
    (∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m2 (.ptr gB.gzBid 0) "gzFile_s" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gzFile_s" fld) ∧
    (∀ fld fd, zStreamSchema.field? fld = some fd → (136 + fd.off + fd.sz ≤ lo ∨ hi ≤ 136 + fd.off) →
      readField? prog.tags m2 (.ptr gB.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" fld) := by
  have hpre1 := gzww_pre_of_post F.1
  obtain ⟨hlib1, hinv1, hmode1, hfresh1, _, _⟩ := hpre1
  obtain ⟨ib, inBlk, hinw, hin_m, _, hin1⟩ := gzww_in_field hinv1 hmode1 hsz hpos
  obtain ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ := hinv1.2.1
  have hgz_own : gB.gzBid ∈ gB.ownedList := by simp [GzWitness.ownedList]
  have hgz_ne_err : gB.gzBid ≠ os1.errnoBlk := by
    rw [hlib1.2.2.errnoBlkEq]; exact (hfresh1 _ hgz_own).2
  have hgz_ib : gB.gzBid ≠ ib := gzw_ne_in hinv1.1 hinw (by simp [GzWitness.ownedList])
  have E : OSLocalEffect m1 m2 os1 os1 [(gB.gzBid, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m1 os1 [(gB.gzBid, lo, hi)]).step_range_mem hmut (by simp [hgz_m]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => readField?_gz_of_osLocalEffect h E hgz_m hgz_ne_err id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; omega))
  have hX : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m2 (.ptr gB.gzBid 0) "gzFile_s" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gzFile_s" fld :=
    fun fld hf => gzw_readField_x_of_memMutRange h hmut hgz_m hgz_ne_err (by omega) fld hf
  have hS : ∀ fld fd, zStreamSchema.field? fld = some fd → (136 + fd.off + fd.sz ≤ lo ∨ hi ≤ 136 + fd.off) →
      readField? prog.tags m2 (.ptr gB.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf hd => readField?_strm_of_osLocalEffect h E hgz_m hgz_ne_err id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hmode2 : readIntField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at *; rw [hG "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode1
  obtain ⟨gzBlk2, hgz2, hmeta2, _⟩ := hmut.2.2 gzBlk hgz_m
  have hinv2 : GzStateInvBase true true c' prog.tags gEnv m2 gB :=
    gzwInv_transfer hinv1 hmode1 hsz hpos hin1
      (fun fld fd hf _ hle _ => hG fld fd hf hle) (fun fld hf => hX fld (hf.elim Or.inl (fun e => Or.inr (Or.inl e))))
      (fun s p hs hp => by
        have hs0 : 0 ≤ s := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, f10, _, _, _, _, _, _, _, _, b6, _⟩ := hinv1
          rw [f10] at hs; cases hs; exact b6
        refine ⟨s, p, ?_, ?_, by omega, hs0, Int.le_refl _⟩
        · unfold readIntField? at hs ⊢; rw [hG "skip" _ (by gz_schema_field_tac) (by decide)]; exact hs
        · unfold readIntField? at hp ⊢; rw [hX "pos" (Or.inr (Or.inr rfl))]; exact hp)
      (fun fld fd hf h16 => hS fld fd hf (Or.inr (by omega)))
      ⟨gzBlk2, hgz2, hmeta2.2.2.2.1.trans hgz_k, hmeta2.2.2.1.trans hgz_p, by rw [hmeta2.1]; exact hgz_sz,
        by rw [hmeta2.2.1]; exact hgz_al⟩
      (fun b _ hb _ => hmut.2.1 b hb)
      (fun blk1 hb1 => ⟨blk1, by rw [hmut.2.1 ib hgz_ib.symm]; exact hb1, BlockMetaEq.refl _, fun hc => by
        rw [hin_m] at hb1; cases hb1; exact hcl hc ib inBlk hinw hin_m⟩)
  have S := gzw_frozenStep_local (gzww_pre_of_post F.1) E
    (fun b ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; rw [← hrb]; exact hgz_own)
    hinv2 hmode2 (gzStrmMsgSafe_of_write hmode2)
  exact ⟨gzw_frozenStepPost_trans F S, hG, hX, hS⟩

end Zlib.Proof.GzwriteWr
