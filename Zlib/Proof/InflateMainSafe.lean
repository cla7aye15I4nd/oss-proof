import Zlib.Proof.InflateMainSafeTop
import Zlib.Proof.InflateMainSafePre
import Zlib.Proof.InflateMainZInv

/-!
# `Zlib.Proof.InflateMainSafe` — `inflate_safe`: `ContractSafe … inflate_contract`

From `inflateSpecG` through `CallSafeSpec.to_contractSafe`: the pre bridge is `ifs_pre`
(`InflateMainSafePre`, gaps G1 / G56 as `IfInvGap`), the `ZlibInv` bridge `ZlibInv.inflate_step`
(`InflateMainZInv`; the window allocated by `updatewindow` joins `owned'`, the view is unchanged).
The contract's `stream_step_post` needs one clause the post does not state (`IfPostWsGap`, G57):
`avail_out' > 0 ∨ state->wsize' = 0 ∨ readable(next_out', 0)`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- Gap G57: the last clause of `stream_step_post` for `inflate`. -/
def IfPostWsGap (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (sb : BlockId) (flush : BitVec 32) ret m' os',
    InflatePreG prog gEnv m0 os0 m os [.ptr sb 0, .int .i32 flush] →
    FrozenInflatePostLG prog gEnv m0 os0 m os [.ptr sb 0, .int .i32 flush] ret m' os' →
    ∀ (stb : BlockId) (nOut' : Val) (aOut' : Nat),
      readField? prog.tags m' (.ptr sb 0) "z_stream_s" "state" = some (.ptr stb 0) →
      readField? prog.tags m' (.ptr sb 0) "z_stream_s" "next_out" = some nOut' →
      readNatField? prog.tags m' (.ptr sb 0) "z_stream_s" "avail_out" = some aOut' →
      aOut' > 0 ∨ readNatField? prog.tags m' (.ptr stb 0) "inflate_state" "wsize" = some 0 ∨
        Readable m' nOut' 0

private theorem ifz_meta {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb al : BlockId → Prop} (h : LocalEffect m m' os os' mr mb al (fun _ => False))
    {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' := by
  by_cases ht : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', h1, h2, _⟩ := h.2.2.2.1 b blk hb ht (fun h => h)
    exact ⟨blk', h1, h2⟩
  · rw [not_or] at ht
    exact ⟨blk, (h.2.2.1 b (by rw [hb]; rfl) ht.1 ht.2 (fun h => h)).trans hb, rfl, rfl, rfl, rfl, rfl⟩

private theorem ifz_wr {m m' : Mem} {p : Val} {n : Nat} (h : Writable m p n)
    (hM : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    Writable m' p n := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := h
  obtain ⟨blk', hb', hs, _, hpe, _, _⟩ := hM b blk hb
  refine ⟨b, off, blk', hp, hb', hpe.trans hperm, ?_⟩
  unfold Mem.inBounds at hin ⊢; rw [hs]; exact hin

private theorem ifz_tc {tags : TypeEnv} {m m' : Mem} {p : Val} {ty : CTy} (h : TypedCell tags m p ty)
    (hM : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    TypedCell tags m' p ty := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin, hal⟩ := h
  obtain ⟨blk', hb', hs, ha, hpe, _, hba⟩ := hM b blk hb
  refine ⟨b, off, blk', hp, hb', hpe.trans hperm, ?_, ?_⟩
  · unfold Mem.inBounds at hin ⊢; rw [hs]; exact hin
  · unfold Mem.isAligned at hal ⊢; rw [ha, hba]; exact hal

private theorem ifz_rd {m m' : Mem} {p : Val} {n : Nat} (h : Readable m p n)
    (heq : ∀ b o, p = .ptr b o → m'.blocks b = m.blocks b) : Readable m' p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, (heq b off hp).trans hb, hin, hby⟩

/-- A pointer disjoint from the header (and its buffers) is outside every header block. -/
private theorem ifz_hdisj {tags : TypeEnv} {m : Mem} {h q : Val} {b : BlockId}
    (hd : HeaderDisjoint tags m h q) (hb : IfHeadBlk tags m h b) : PtrBlock q ≠ some b := by
  obtain ⟨d0, de, dn, dc⟩ := hd
  rcases hb with hb | ⟨f, hf, p, hrd, hpb⟩
  · exact d0 b hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact de p hrd b hpb
    · exact dn p hrd b hpb
    · exact dc p hrd b hpb

end Zlib.Proof.InflateMain
