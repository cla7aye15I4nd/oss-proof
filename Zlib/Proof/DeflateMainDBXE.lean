import Zlib.Proof.DeflateMainDBFin

/-!
# `deflate()` — the extra consumer clauses at the dispatch returns (`Zlib.Proof.DeflateMainDBXE`)

`DMBlockSymRest`: the block-post `sym_next` rest clause (spec-pass item: block functions leave
`sym_next ≠ 0 → block_start < strstart`). `dmDBRetXE_of`: `DMDBRetXE` from it.
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- Named gap (spec pass, block post): the `sym_next` rest clause after a block function. -/
def DMBlockSymRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ mm os sb soff (flush : BitVec IntKind.i32.bits) dw (r : BitVec IntKind.u32.bits) m1 os1,
    DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw →
    FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 r) m1 os1 →
    ∀ sn, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn ≠ 0 →
      ∃ bs ss, readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ bs < ss

theorem dmDBRetXE_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (gs : DMBlockSymRest prog gEnv m0 os0) :
    DMDBRetXE B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  obtain ⟨hsbo, hne, _, _, _, _, _, _, _⟩ := dm_db_m3 E
  obtain ⟨_, _, f0, _, _, _, _, _, _, _, _, _, hdw, _, hinv3, hd, _⟩ := E
  subst hdw
  obtain ⟨⟨_, _, hinvm, _, hlfm, _, h7, _, _⟩, _⟩ := hd
  have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
      m1 os1 := by
    obtain ⟨c, hc, hpo'⟩ := hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo'; exact hpo'
    · rw [B.huff.post_eq] at hpo'; exact hpo'
    · rw [B.rle.post_eq] at hpo'; exact hpo'
    · rw [B.fast.post_eq] at hpo'; exact hpo'
    · rw [B.slow.post_eq] at hpo'; exact hpo'
  obtain ⟨_, hr23, _, hflds⟩ := dm_blk_r3 hinvm hbp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hinv1⟩ := dm_blk_t hinvm hbp
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => hsbo (e ▸ hstO)
  obtain ⟨stb1, hstb1, _⟩ := hinv1.owned_heap dw.stBid hstO
  have hF2 : ∀ fld, fld ≠ "status" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := by
    rcases h2 with ⟨_, hmut, _⟩ | ⟨_, rfl⟩
    · exact dm_st_rf h hmut hstb1 hne
    · exact fun _ _ => rfl
  obtain ⟨stb2, hstb2⟩ : ∃ b, m2.blocks dw.stBid = some b := by
    rcases h2 with ⟨_, hmut, _⟩ | ⟨_, rfl⟩
    · obtain ⟨b, hb, _⟩ := hmut.2.2 stb1 hstb1; exact ⟨b, hb⟩
    · exact ⟨_, hstb1⟩
  have hF3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := by
    rcases hlf with ⟨_, hmut, _⟩ | ⟨_, rfl⟩
    · exact dm_lf_rf h hmut hstb2 hne
    · exact fun _ _ => rfl
  have hF : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
      readField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2' => (hF3 fld h2').trans (hF2 fld h1)
  refine ⟨fun sb' soff' fl r dw' aO' ha' _ _ hi h1 h2' => ?_, fun hf sb' soff' fl r dw' ha' _ _ hf4 hi => ?_,
    fun hs r _ _ sb' soff' fl dw' sn ha' hi g1 g2 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rcases hlf with ⟨ha0, hmut, _⟩ | ⟨_, rfl⟩
    · rw [readNatField?_congr_block _ (hmut.2.1 sb hsbst), ha, ha0] at h1
      injection h1 with e; exact absurd e.symm h2'
    · have e2 : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" =
          readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "last_flush" := by
        unfold readIntField?; rw [hF2 _ (by decide), hflds _ (by simp)]
      rw [e2, hlfm]; simp; omega
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    intro h6
    rcases hb02 with b0 | b2
    · have em : m2 = m1 := by
        rcases h2 with ⟨hb, _⟩ | ⟨_, e⟩
        · omega
        · exact e
      subst em
      have e2 : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "status" =
          readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" := by
        unfold readIntField?; rw [hF3 _ (by decide), hflds _ (by simp)]
      rw [e2] at h6
      exact hf4 (hf _ _ _ dw rfl hinv3 (h7 h6))
    · exact hf4 (hr23 (Or.inl (dm_u32_toInt b2 (by decide))))
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    have eN : ∀ f, f ≠ "status" → f ≠ "last_flush" →
        readNatField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" f =
          readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" f :=
      fun f h1 h2' => by unfold readNatField?; rw [hF f h1 h2']
    have eI : ∀ f, f ≠ "status" → f ≠ "last_flush" →
        readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" f =
          readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" f :=
      fun f h1 h2' => by unfold readIntField?; rw [hF f h1 h2']
    rw [eN _ (by decide) (by decide)] at g1
    obtain ⟨bs', ss', b1, b2', b3⟩ := gs mm os sb soff flush dw bs m1 os1 hinvm hbp sn g1 g2
    exact ⟨bs', ss', (eI _ (by decide) (by decide)).trans b1, (eN _ (by decide) (by decide)).trans b2', b3⟩

end Zlib.Proof.DeflateMain
