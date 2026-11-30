import Zlib.Proof.Gzread.Load.Post12

/-! # `gz_load` exits after a final `read` and one `gz_state` store (`Zlib.Proof.GzreadLoadPost13`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzLoad_fin_afterRead {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {m : Mem} {os : OSState} {gw : GzWitness} {bb : BlockId} {bo : Nat} {len : BitVec 32}
    {hb : BlockId} {hoff : Int64} {m1 m2 m3 mc : Mem} {osc : OSState} {hv : BitVec 32}
    {fd : BitVec 32} {off : Int64} {cnt : BitVec 64} {rv : Val} {m' mf : Mem} {os' : OSState} {o : Nat}
    {again' eof' : Int}
    (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff)
    (hw1 : Sem.writeVal m gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1)
    (hw2 : Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2)
    (hw3 : Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3)
    (hrel : GzLoadLoopRel strict bb bo len hb hoff m3 os mc osc hv)
    (hrd : Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv)) (hle : hv.toNat ≤ len.toNat)
    (hp : ReadPost mc osc [.int .i32 fd, .ptr bb off, .int .u64 cnt] rv m' os')
    (hkeep : ∀ blk, mc.blocks bb = some blk → m'.blocks bb = some blk)
    (hbudeq : os'.readBudget = osc.readBudget)
    (hw : Sem.writeVal m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((o : Nat) : Int))) (.int .i32) (.int .i32 1) = some mf)
    (ho : o = 76 ∨ o = 88)
    (hagain : readIntField? prog.tags mf (.ptr gw.gzBid 0) "gz_state" "again" = some again')
    (heof : readIntField? prog.tags mf (.ptr gw.gzBid 0) "gz_state" "eof" = some eof')
    (hageof : eof' ≠ 0 → again' = 0 ∨ readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hextra : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 → eof' ≠ 0 → again' = 0) :
    GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf os' hv again' eof' := by
  obtain ⟨effD, _, hpresc⟩ := W.toLoopExit hw1 hw2 hw3 hrel
  have heffL := hrel.1
  have herrEq : osc.errnoBlk = os.errnoBlk := heffL.2.1
  obtain ⟨gblk, hgb, _⟩ := W.step.2.1.2.1
  have hgs : os.strerrorBlk ≠ some gw.gzBid :=
    fun hs => (W.step.2.2.2.2.1 _ hs).1 (by simp [GzWitness.ownedList])
  have hbbs : os.strerrorBlk ≠ some bb := fun hs => W.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs)))))
  obtain ⟨b1, o1, bblk, hp1, hbbm, _, _⟩ := W.wr
  cases hp1
  obtain ⟨bblkc, hbbc, _⟩ := OSLocalEffect.some_of_some effD hbbm W.bb_ne_err hbbs
  obtain ⟨eblk, heb, _⟩ := W.step.1.2.2.errnoValid
  obtain ⟨eblkc, hebc, _, _⟩ := effD.2.2.2.2.2.2.1 eblk heb id
    (fun hs => absurd hs (fun hs' => (W.step.2.2.2.2.1 _ hs').2.2.1 rfl))
  have hkeep' : m'.blocks bb = mc.blocks bb := by rw [hkeep bblkc hbbc, hbbc]
  have effR := OSLocalEffect.of_readPost_keep hp hkeep' ⟨eblkc, by rw [herrEq]; exact hebc⟩
    (by rw [herrEq]; exact W.bb_ne_err)
  obtain ⟨gblkc, hgbc, _⟩ := OSLocalEffect.some_of_some effD hgb W.gz_ne_err hgs
  have hstrR : os'.strerrorBlk = osc.strerrorBlk := hp.2.2.1
  have hstrL : osc.strerrorBlk = os.strerrorBlk := hrel.2.1
  have hgb' : m'.blocks gw.gzBid = mc.blocks gw.gzBid :=
    effR.2.2.2.2.1 _ (by simp [hgbc]) (fun ⟨_, h, _⟩ => by cases h) id id (by rw [herrEq]; exact W.gz_ne_err)
      (fun _ => hstrR)
  rw [← hgb'] at hgbc
  have ho' : (Int64.ofInt (Int64.toInt 0 + ((o : Nat) : Int))).toInt.toNat = o := by
    rcases ho with rfl | rfl <;> decide
  have hmutW := memMutRange_of_writeVal_int hgbc hw
  rw [ho'] at hmutW
  have eF0 : OSLocalEffect m mc os osc (gzLoadMrF gw.gzBid bb bo len hb hoff) (fun _ => False) (fun _ => False) (fun _ => False) :=
    effD.mono (fun b i ⟨r, hr, h1, h2, h3⟩ => by
        simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨_, .head _, h1, h2, h3⟩
        · exact ⟨_, .tail _ (.tail _ (.head _)), h1, h2, h3⟩
        · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h1, h2, h3⟩)
      (fun b ⟨r, hr, h1⟩ => by
        simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨_, .head _, h1⟩
        · exact ⟨_, .tail _ (.tail _ (.head _)), h1⟩
        · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h1⟩)
      (fun _ h => h) (fun _ h => h)
  have eF1 := OSLocalEffect.trans_clean (a' := fun _ => False) eF0 effR (fun _ _ hf => hf) (fun _ h => h.elim id id)
  have hmemo : (gw.gzBid, o, o + 4) ∈ gzLoadMrF gw.gzBid bb bo len hb hoff := by
    rcases ho with rfl | rfl
    · exact .head _
    · exact .tail _ (.head _)
  have eF2 := OSLocalEffect.step_range_mem eF1 hmutW (by simp [hgbc]) hmemo (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨hb1, ho1, hblk1, hp1, hhb1, _⟩ := W.cell
  cases hp1
  obtain ⟨hblkc, hhbc, _⟩ := OSLocalEffect.some_of_some effD hhb1 W.he (fun hs => W.hs hb hs rfl)
  have hhbR : m'.blocks hb = mc.blocks hb :=
    effR.2.2.2.2.1 _ (by simp [hhbc]) (fun ⟨_, h, _⟩ => by cases h) id id (by rw [herrEq]; exact W.he)
      (fun _ => hstrR)
  have hrdf : Sem.readVal prog.tags mf hb hoff (.int .u32) = some (.int .u32 hv) := by
    rw [← hrd, ← readVal_congr_block_gz prog.tags hhbR]
    by_cases hg : hb = gw.gzBid
    · subst hg
      have h0 := W.hgzhb rfl; subst h0
      exact readVal_eq_of_memMutRange (tags := prog.tags) (os := os) hmutW hgbc W.gz_ne_err (by decide)
        (Or.inr (by rw [sizeofTy_int]; rcases ho with rfl | rfl <;> decide))
    · exact readVal_congr_block_gz prog.tags (writeVal_blocks_ne hw hg)
  have hbbf : mf.blocks bb = mc.blocks bb := (writeVal_blocks_ne hw W.bb_ne_gz).trans hkeep'
  exact
    ⟨W.step, W.cell, W.hpath, W.hmsg, W.he, W.hs, W.hstrm, W.hin, W.hout, W.hgzhb,
      W.wr, W.bo_lt, W.disj, W.gzc, W.disj2, W.pos1, W.sz, eF2,
      hstrR.trans hstrL, hrdf, hle, fun bc hbc i hi => hrel.2.2.2.1 bc (hbbf ▸ hbc) i hi,
      fun b0 bc hb0 hbc i hi => hpresc b0 bc hb0 (hbbf ▸ hbc) i hi,
      fun hpos rb hrb => by rw [hbudeq]; exact hrel.2.2.2.2.2.2.1 hpos rb hrb,
      fun rb hrb => by rw [hbudeq]; exact hrel.2.2.2.2.2.2.2 rb hrb,
      hagain, heof, hageof, hextra⟩

theorem gzLoad_post_afterRead {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {m : Mem} {os : OSState} {gw : GzWitness} {bb : BlockId} {bo : Nat} {len : BitVec 32}
    {hb : BlockId} {hoff : Int64} {m1 m2 m3 mc : Mem} {osc : OSState} {hv : BitVec 32}
    {fd : BitVec 32} {off : Int64} {cnt : BitVec 64} {rv : Val} {m' mf : Mem} {os' : OSState} {o : Nat}
    {again' eof' : Int}
    (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff)
    (hw1 : Sem.writeVal m gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1)
    (hw2 : Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2)
    (hw3 : Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3)
    (hrel : GzLoadLoopRel strict bb bo len hb hoff m3 os mc osc hv)
    (hrd : Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv)) (hle : hv.toNat ≤ len.toNat)
    (hp : ReadPost mc osc [.int .i32 fd, .ptr bb off, .int .u64 cnt] rv m' os')
    (hkeep : ∀ blk, mc.blocks bb = some blk → m'.blocks bb = some blk)
    (hbudeq : os'.readBudget = osc.readBudget)
    (hw : Sem.writeVal m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((o : Nat) : Int))) (.int .i32) (.int .i32 1) = some mf)
    (ho : o = 76 ∨ o = 88)
    (hagain : readIntField? prog.tags mf (.ptr gw.gzBid 0) "gz_state" "again" = some again')
    (heof : readIntField? prog.tags mf (.ptr gw.gzBid 0) "gz_state" "eof" = some eof')
    (hbud0 : hv.toNat = 0 → eof' ≠ 0)
    (hageof : eof' ≠ 0 → again' = 0 ∨ readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hextra : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 → eof' ≠ 0 → again' = 0) :
    FrozenGzLoadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
      (.int .i32 0) mf os' := by
  exact (gzLoad_fin_afterRead W hw1 hw2 hw3 hrel hrd hle hp hkeep hbudeq hw ho hagain heof hageof hextra).post
    (fun h0 => ⟨hbud0 h0, hbudeq.trans (hrel.2.2.2.2.2.1 h0)⟩)

end Zlib.Proof
