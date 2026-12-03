import VCGen.Auto
import Zlib.Proof.Core.FrozenSpecs

/-!
# Shared Zlib Proof Automation & Framing Helpers (`Zlib.Proof.AutoHelpers`)

Reusable 1-line helpers shared across all Stage-1/2/3 Zlib safety & termination proofs:
1. `StackSlotExt` and `dropBlks` monotonicity/framing lemmas for `LibGlobalsOk`, `Readable`,
   `Writable`, `TypedCell`, `CString`, `OptCString`, `SafeFmtString`, `HeapRwBlock`,
   `readField?`/`readNatField?`/`readIntField?`, `CodeTableValid`, `StreamAccumulatorsInit`,
   `InflateStateInv`, `InflateBackInv`, `DeflateStateInvCore`, `DeflateStateInv`,
   `GzStateInvCore`, `GzStateInv`, `ZlibInv`, `MemBlocksUnchanged`, and `PreservesOutsideRange`.
2. `LocalEffect` / `OSLocalEffect` -> `StackPostPreserved`, `PreservesBlockMeta`, and
   `PreservesOutsideRange` bridges.
3. `TypedCell` / `HeapRwBlock` -> `StructAt` constructors and `readField?` bridges.
4. `ArgsWellTyped` destructors (arities 0–5) and `ZlibInv` witness lookup/update combinators.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

/-! ## 1. `StackSlotExt` & `dropBlks` Monotonicity / Framing Lemmas -/

theorem _root_.VCGen.StackSlotExt.libGlobalsOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m_clean os) :
    LibGlobalsOk prog gEnv m0 os0 m os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hsz, hal, hperm, hkind⟩ := hbase.errnoValid
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
  · intro b hm0b hne
    have hmeq : m_clean.blocks b = m0.blocks b := hbase.roGlobals b hm0b hne
    have hms : (m_clean.blocks b).isSome = true := by rw [hmeq]; exact hm0b
    rw [hslot.agree b (hslot.not_mem_of_isSome hms), hmeq]
  · exact ⟨eblk, hslot.blocks_eq_of_some heblk, hsz, hal, hperm, hkind⟩

theorem _root_.VCGen.StackSlotExt.drop_libGlobalsOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hlib_clean : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hlib_after : LibGlobalsOk prog gEnv m0 os0 m_after os') :
    LibGlobalsOk prog gEnv m0 os0 (dropBlks m_after bs) os' := by
  rcases hlib_after with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hsz, hal, hperm, hkind⟩ := hbase.errnoValid
  have herr_not : os'.errnoBlk ∉ bs := by
    obtain ⟨eblk0, heblk0, _⟩ := hlib_clean.2.2.errnoValid
    have heq : os'.errnoBlk = os.errnoBlk := hbase.errnoBlkEq.trans hlib_clean.2.2.errnoBlkEq.symm
    rw [heq]
    exact hslot.not_mem_of_some heblk0
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
  · intro b hm0b hne
    have hm_clean_some : (m_clean.blocks b).isSome = true := by
      rw [hlib_clean.2.2.roGlobals b hm0b hne]; exact hm0b
    have hnot : b ∉ bs := hslot.not_mem_of_isSome hm_clean_some
    rw [dropBlks_blocks_not_mem m_after bs hnot]
    exact hbase.roGlobals b hm0b hne
  · exact ⟨eblk, by rw [dropBlks_blocks_not_mem m_after bs herr_not]; exact heblk,
      hsz, hal, hperm, hkind⟩

theorem _root_.VCGen.StackSlotExt.readable {m_clean m : Mem} {p : Val} {len : Nat} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : Readable m_clean p len) : Readable m p len := by
  rcases h with ⟨b, off, blk, rfl, hb, hin, hbytes⟩
  exact ⟨b, off, blk, rfl, hslot.blocks_eq_of_some hb, hin, hbytes⟩

theorem _root_.VCGen.StackSlotExt.writable {m_clean m : Mem} {p : Val} {len : Nat} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : Writable m_clean p len) : Writable m p len := by
  rcases h with ⟨b, off, blk, rfl, hb, hp, hin⟩
  exact ⟨b, off, blk, rfl, hslot.blocks_eq_of_some hb, hp, hin⟩

theorem _root_.VCGen.StackSlotExt.optReadable {m_clean m : Mem} {p : Val} {len : Nat} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : OptReadable m_clean p len) : OptReadable m p len :=
  h.elim Or.inl (fun hr => Or.inr (hslot.readable hr))

theorem _root_.VCGen.StackSlotExt.optWritable {m_clean m : Mem} {p : Val} {len : Nat} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : OptWritable m_clean p len) : OptWritable m p len :=
  h.elim Or.inl (fun hw => Or.inr (hslot.writable hw))

theorem _root_.VCGen.StackSlotExt.typedCell {tags : TypeEnv} {m_clean m : Mem} {p : Val} {ty : CTy}
    {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (h : TypedCell tags m_clean p ty) : TypedCell tags m p ty := by
  rcases h with ⟨b, off, blk, rfl, hb, hp, hin, hal⟩
  exact ⟨b, off, blk, rfl, hslot.blocks_eq_of_some hb, hp, hin, hal⟩

theorem _root_.VCGen.StackSlotExt.optTypedCell {tags : TypeEnv} {m_clean m : Mem} {p : Val} {ty : CTy}
    {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (h : OptTypedCell tags m_clean p ty) : OptTypedCell tags m p ty :=
  h.elim Or.inl (fun ht => Or.inr (hslot.typedCell ht))

theorem _root_.VCGen.StackSlotExt.strlenAt {m_clean m : Mem} {b : BlockId} {off : Int64} {len : Nat}
    {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (h : m_clean.strlenAt b off = some len) : m.strlenAt b off = some len := by
  cases hb : m_clean.blocks b with
  | none => unfold Mem.strlenAt at h; rw [hb] at h; cases h
  | some blk =>
    exact strlenAt_congr_block (hslot.agree b (hslot.not_mem_of_some hb)) h

theorem _root_.VCGen.StackSlotExt.cString {m_clean m : Mem} {p : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : CString m_clean p) : CString m p := by
  rcases h with ⟨b, off, len, rfl, hlen⟩
  exact ⟨b, off, len, rfl, hslot.strlenAt hlen⟩

theorem _root_.VCGen.StackSlotExt.optCString {m_clean m : Mem} {p : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : OptCString m_clean p) : OptCString m p :=
  h.elim Or.inl (fun hc => Or.inr (hslot.cString hc))

theorem _root_.VCGen.StackSlotExt.safeFmtString {m_clean m : Mem} {p : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : SafeFmtString m_clean p) : SafeFmtString m p := by
  rcases h with ⟨b, off, rfl, len, bytes, fmtBytes, hlen, hrd, hconc, hno⟩
  have hb_some : ∃ blk, m_clean.blocks b = some blk := by
    cases hb : m_clean.blocks b with
    | none => unfold Mem.strlenAt at hlen; rw [hb] at hlen; cases hlen
    | some blk => exact ⟨blk, rfl⟩
  obtain ⟨blk, hb⟩ := hb_some
  have heq : m.blocks b = m_clean.blocks b := hslot.agree b (hslot.not_mem_of_some hb)
  refine ⟨b, off, rfl, len, bytes, fmtBytes, strlenAt_congr_block heq hlen, ?_, hconc, hno⟩
  unfold Mem.readBytes at hrd ⊢
  rw [heq]
  exact hrd

theorem _root_.VCGen.StackSlotExt.heapRwBlock {m_clean m : Mem} {b : BlockId} {ms ma : Nat} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : HeapRwBlock m_clean b ms ma) :
    HeapRwBlock m b ms ma := by
  rcases h with ⟨blk, hb, rest⟩
  exact ⟨blk, hslot.blocks_eq_of_some hb, rest⟩

theorem _root_.VCGen.StackSlotExt.readVal_of_some {tags : TypeEnv} {m_clean m : Mem} {b : BlockId}
    {off : Int64} {ty : CTy} {v : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hb_some : (m_clean.blocks b).isSome = true)
    (h : Sem.readVal tags m_clean b off ty = some v) :
    Sem.readVal tags m b off ty = some v := by
  rw [readVal_eq_of_blocks_eq tags (hslot.agree b (hslot.not_mem_of_isSome hb_some))]
  exact h

theorem _root_.VCGen.StackSlotExt.readField?_of_some {tags : TypeEnv} {m_clean m : Mem} {b : BlockId}
    {off : Int64} {st fld : String} {v : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hb_some : (m_clean.blocks b).isSome = true)
    (h : readField? tags m_clean (.ptr b off) st fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  rw [readField?_congr_block tags (hslot.agree b (hslot.not_mem_of_isSome hb_some))]
  exact h

theorem _root_.VCGen.StackSlotExt.readNatField?_of_some {tags : TypeEnv} {m_clean m : Mem} {b : BlockId}
    {off : Int64} {st fld : String} {n : Nat} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hb_some : (m_clean.blocks b).isSome = true)
    (h : readNatField? tags m_clean (.ptr b off) st fld = some n) :
    readNatField? tags m (.ptr b off) st fld = some n := by
  rw [readNatField?_congr_block tags (hslot.agree b (hslot.not_mem_of_isSome hb_some))]
  exact h

theorem _root_.VCGen.StackSlotExt.readIntField?_of_some {tags : TypeEnv} {m_clean m : Mem} {b : BlockId}
    {off : Int64} {st fld : String} {i : Int} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hb_some : (m_clean.blocks b).isSome = true)
    (h : readIntField? tags m_clean (.ptr b off) st fld = some i) :
    readIntField? tags m (.ptr b off) st fld = some i := by
  rw [readIntField?_congr_block tags (hslot.agree b (hslot.not_mem_of_isSome hb_some))]
  exact h

theorem _root_.VCGen.StackSlotExt.codeTableValid {tags : TypeEnv} {m_clean m : Mem} {p : Val}
    {root count : Nat} {isDist : Bool} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (h : CodeTableValid tags m_clean p root count isDist) :
    CodeTableValid tags m p root count isDist := by
  rcases h with ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hslots⟩
  exact CodeTableValid.congr_block rfl (hslot.agree b (hslot.not_mem_of_some hb))
    ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hslots⟩

theorem _root_.VCGen.StackSlotExt.streamAccumulatorsInit {tags : TypeEnv} {m_clean m : Mem}
    {b : BlockId} {off : Int64} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hb_some : (m_clean.blocks b).isSome = true)
    (h : StreamAccumulatorsInit tags m_clean (.ptr b off)) :
    StreamAccumulatorsInit tags m (.ptr b off) :=
  h.congr_block (hslot.agree b (hslot.not_mem_of_isSome hb_some))

theorem _root_.VCGen.StackSlotExt.inflateAccumulatorsInit {tags : TypeEnv} {m_clean m : Mem}
    {b : BlockId} {off : Int64} {wrap : Int} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hb_some : (m_clean.blocks b).isSome = true)
    (h : InflateAccumulatorsInit tags m_clean (.ptr b off) wrap) :
    InflateAccumulatorsInit tags m (.ptr b off) wrap :=
  h.congr_block (hslot.agree b (hslot.not_mem_of_isSome hb_some))

theorem _root_.VCGen.StackSlotExt.inflateStateInv {tags : TypeEnv} {gEnv : Env} {m_clean m : Mem}
    {sb : BlockId} {soff : Int64} {iw : InflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_some : (m_clean.blocks sb).isSome = true)
    (h : InflateStateInv tags gEnv m_clean (.ptr sb soff) iw) :
    InflateStateInv tags gEnv m (.ptr sb soff) iw := by
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_isSome hsb_some)
  refine h.congr_blocks rfl ?_
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq⟩
    (fun b blk hb _ _ => hslot.agree b (hslot.not_mem_of_some hb))
  intro b hb
  obtain ⟨blk, hbm, _, _⟩ := h.owned_heap b hb
  exact hslot.agree b (hslot.not_mem_of_some hbm)

theorem _root_.VCGen.StackSlotExt.inflateBackInv {tags : TypeEnv} {m_clean m : Mem}
    {sb : BlockId} {soff : Int64} {ibw : InflateBackWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_some : (m_clean.blocks sb).isSome = true)
    (h : InflateBackInv tags m_clean (.ptr sb soff) ibw) :
    InflateBackInv tags m (.ptr sb soff) ibw := by
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_isSome hsb_some)
  rcases h.1 with ⟨stblk, hstb, _⟩
  exact h.congr_blocks (hslot.agree ibw.stBid (hslot.not_mem_of_some hstb))
    (hslot.writable h.2.2.2.2.2.1)
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq⟩

theorem _root_.VCGen.StackSlotExt.deflateStateInvCore {tags : TypeEnv} {gEnv : Env} {m_clean m : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_some : (m_clean.blocks sb).isSome = true)
    (h : DeflateStateInvCore tags gEnv m_clean (.ptr sb soff) dw) :
    DeflateStateInvCore tags gEnv m (.ptr sb soff) dw := by
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_isSome hsb_some)
  refine h.congr_blocks ?_
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq⟩
  intro b hb
  obtain ⟨blk, hbm, _, _⟩ := h.owned_heap b hb
  exact hslot.agree b (hslot.not_mem_of_some hbm)

theorem _root_.VCGen.StackSlotExt.deflateStateInv {tags : TypeEnv} {gEnv : Env} {m_clean m : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_some : (m_clean.blocks sb).isSome = true)
    (h : DeflateStateInv tags gEnv m_clean (.ptr sb soff) dw) :
    DeflateStateInv tags gEnv m (.ptr sb soff) dw := by
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_isSome hsb_some)
  refine h.congr_blocks ?_
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq⟩
  intro b hb
  obtain ⟨blk, hbm, _, _⟩ := h.owned_heap b hb
  exact hslot.agree b (hslot.not_mem_of_some hbm)

theorem _root_.VCGen.StackSlotExt.gzStateInvBase {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env}
    {m_clean m : Mem} {gw : GzWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (h : GzStateInvBase tP cX cI tags gEnv m_clean gw) :
    GzStateInvBase tP cX cI tags gEnv m gw := by
  refine h.congr_blocks ?_ (fun b blk hb _ _ => hslot.agree b (hslot.not_mem_of_some hb))
  intro b hb
  obtain ⟨blk, hbm, _, _⟩ := h.owned_heap b hb
  exact hslot.agree b (hslot.not_mem_of_some hbm)

theorem _root_.VCGen.StackSlotExt.gzStateInvCore {cX cI : Bool} {tags : TypeEnv} {gEnv : Env}
    {m_clean m : Mem} {gw : GzWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (h : GzStateInvCore cX cI tags gEnv m_clean gw) :
    GzStateInvCore cX cI tags gEnv m gw :=
  hslot.gzStateInvBase h

theorem _root_.VCGen.StackSlotExt.gzStateInv {tags : TypeEnv} {gEnv : Env} {m_clean m : Mem}
    {gw : GzWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : GzStateInv tags gEnv m_clean gw) :
    GzStateInv tags gEnv m gw :=
  hslot.gzStateInvBase h

theorem _root_.VCGen.StackSlotExt.drop_memBlocksUnchanged {m_clean m m_after : Mem} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hu : MemBlocksUnchanged m m_after) :
    MemBlocksUnchanged m_clean (dropBlks m_after bs) := by
  refine ⟨Nat.le_trans hslot.next_le (by rw [dropBlks_nextBlock]; exact hu.1), fun b => ?_⟩
  by_cases hm : b ∈ bs
  · rw [dropBlks_blocks_mem m_after bs hm, hslot.abs_clean b hm]
  · rw [dropBlks_blocks_not_mem m_after bs hm, hu.2 b, hslot.agree b hm]

theorem _root_.VCGen.StackSlotExt.drop_preservesOutsideRange {m_clean m m_after : Mem} {b : BlockId}
    {off : Int64} {len : Nat} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hnot : b ∉ bs)
    (hp : PreservesOutsideRange m m_after b off len) :
    PreservesOutsideRange m_clean (dropBlks m_after bs) b off len := by
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · obtain ⟨blk', hb', hm⟩ := hp.1 blk (hslot.blocks_eq_of_some hb)
    exact ⟨blk', by rw [dropBlks_blocks_not_mem m_after bs hnot]; exact hb', hm⟩
  · obtain ⟨blk', hb', hby⟩ := hp.2 blk (hslot.blocks_eq_of_some hb)
    exact ⟨blk', by rw [dropBlks_blocks_not_mem m_after bs hnot]; exact hb', hby⟩

theorem _root_.VCGen.StackSlotExt.drop_blocks_eq_of_nonStack {m_clean m m_after : Mem} {bs : List BlockId}
    {b : BlockId} {blk : Block}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hb : m_after.blocks b = some blk) (hns : blk.kind ≠ .stack) :
    b ∉ bs ∧ (dropBlks m_after bs).blocks b = some blk := by
  have hnot : b ∉ bs := by
    intro hm
    obtain ⟨b0, hb0, hk0⟩ := hslot.is_stack b hm
    have heq := hstk b hm b0 hb0 hk0
    rw [heq] at hb; cases hb; exact hns hk0
  exact ⟨hnot, by rw [dropBlks_blocks_not_mem m_after bs hnot]; exact hb⟩

/-! ## 2. `LocalEffect` / `OSLocalEffect` -> `StackPostPreserved` & `PreservesOutsideRange` -/

theorem LocalEffect.to_stackPostPreserved {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {mutSet : BlockSet}
    (heff : LocalEffect m m' os os' mr mb a f)
    (hmut : ∀ b, (TouchesBlock mr b ∨ mb b) → mutSet b) :
    StackPostPreserved m m' mutSet := by
  rcases heff with ⟨hnext, _, hp, hm, hfr, _⟩
  refine ⟨hnext, fun b blk hb hk => ?_⟩
  have hnf : ¬ f b := by
    intro hf
    obtain ⟨blk0, hb0, hk0, _⟩ := hfr b hf
    rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
  refine ⟨fun hnm => ?_, ?_⟩
  · have hnt : ¬ TouchesBlock mr b := fun ht => hnm (hmut b (Or.inl ht))
    have hnmb : ¬ mb b := fun hmb => hnm (hmut b (Or.inr hmb))
    rw [hp b (by simp [hb]) hnt hnmb hnf, hb]
  · by_cases htm : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb htm hnf
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
    · have hnot := not_or.mp htm
      have heq := hp b (by simp [hb]) hnot.1 hnot.2 hnf
      exact ⟨blk, heq.trans hb, hk⟩

theorem OSLocalEffect.to_stackPostPreserved {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {mutSet : BlockSet}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    (hmut : ∀ b, (TouchesBlock mr b ∨ mb b) → mutSet b)
    (herr_ns : ∀ blk, m.blocks os.errnoBlk = some blk → blk.kind ≠ .stack)
    (hstr_ns : ∀ sb blk, os.strerrorBlk = some sb → m.blocks sb = some blk → blk.kind ≠ .stack) :
    StackPostPreserved m m' mutSet := by
  rcases heff with ⟨hnext, _, _, _, hp, hm, hew, hfr, _, _⟩
  refine ⟨hnext, fun b blk hb hk => ?_⟩
  have hnf : ¬ f b := by
    intro hf
    obtain ⟨blk0, hb0, hk0, _⟩ := hfr b hf
    rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
  have hne : b ≠ os.errnoBlk := fun heq => herr_ns blk (heq ▸ hb) hk
  have hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk :=
    fun hs => False.elim (hstr_ns b blk hs hb hk)
  refine ⟨fun hnm => ?_, ?_⟩
  · have hnt : ¬ TouchesBlock mr b := fun ht => hnm (hmut b (Or.inl ht))
    have hnmb : ¬ mb b := fun hmb => hnm (hmut b (Or.inr hmb))
    rw [hp b (by simp [hb]) hnt hnmb hnf hne hse, hb]
  · by_cases htm : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb hne htm hnf hse
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
    · have hnot := not_or.mp htm
      have heq := hp b (by simp [hb]) hnot.1 hnot.2 hnf hne hse
      exact ⟨blk, heq.trans hb, hk⟩

theorem LocalEffect.to_preservesOutsideRange {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {b : BlockId} {off : Int64} {len : Nat}
    (heff : LocalEffect m m' os os' mr mb a f)
    (hnmb : ¬ mb b) (hnf : ¬ f b)
    (hsub : ∀ i, InMutRanges mr b i → off.toInt ≤ (i : Int) ∧ (i : Int) < off.toInt + len) :
    PreservesOutsideRange m m' b off len := by
  rcases heff with ⟨_, _, hp, hm, _, _⟩
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · by_cases ht : TouchesBlock mr b
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb (Or.inl ht) hnf
      exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
    · have heq := hp b (by simp [hb]) ht hnmb hnf
      exact ⟨blk, heq.trans hb, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases ht : TouchesBlock mr b
    · obtain ⟨blk', hb', _, hbytes⟩ := hm b blk hb (Or.inl ht) hnf
      refine ⟨blk', hb', fun i hi => hbytes hnmb i (fun hin => ?_)⟩
      have hbd := hsub i hin
      omega
    · have heq := hp b (by simp [hb]) ht hnmb hnf
      exact ⟨blk, heq.trans hb, fun _ _ => rfl⟩

/-- A write outside a typed object preserves a field read even if both live in one allocation. -/
theorem PreservesOutsideRange.readField?_of_disjoint_cell {tags : TypeEnv} {m m' : Mem}
    {b : BlockId} {base out : Int64} {len : Nat} {st fld : String} {s : StructSchema} {fd : FieldDesc}
    (pres : PreservesOutsideRange m m' b out len) (layout : StructLayoutOK tags s)
    (ty : s.ty = .structTy st) (field : s.field? fld = some fd)
    (cell : TypedCell tags m (.ptr b base) (.structTy st))
    (apart : out.toInt + len ≤ base.toInt ∨ base.toInt + s.size ≤ out.toInt) :
    readField? tags m' (.ptr b base) st fld = readField? tags m (.ptr b base) st fld := by
  obtain ⟨_, _, blk, hp, hb, _, hin, _⟩ := cell
  cases hp
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem field
  have hfits := (layout.fieldMeta hmem).2.1
  have hfieldSize := (layout.fieldSizesAligns fd hmem).1
  have objectSize : sizeofTy tags (.structTy st) = s.size := ty ▸ layout.sizeEq
  rw [objectSize] at hin
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hlim := blk.sizeLt
  rw [ptrDiffLimit_val] at hlim
  exact pres.readField?_outside tags hb (layout.fieldLayout?_some (by rw [ty]) field)
    (by omega) (by omega) (by omega)

theorem OSLocalEffect.to_preservesOutsideRange {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {b : BlockId} {off : Int64} {len : Nat}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    (hnmb : ¬ mb b) (hnf : ¬ f b) (hne : b ≠ os.errnoBlk)
    (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)
    (hsub : ∀ i, InMutRanges mr b i → off.toInt ≤ (i : Int) ∧ (i : Int) < off.toInt + len) :
    PreservesOutsideRange m m' b off len := by
  rcases heff with ⟨_, _, _, _, hp, hm, _, _, _, _⟩
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · by_cases ht : TouchesBlock mr b
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb hne (Or.inl ht) hnf hse
      exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
    · have heq := hp b (by simp [hb]) ht hnmb hnf hne hse
      exact ⟨blk, heq.trans hb, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases ht : TouchesBlock mr b
    · obtain ⟨blk', hb', _, hbytes⟩ := hm b blk hb hne (Or.inl ht) hnf hse
      refine ⟨blk', hb', fun i hi => hbytes hnmb i (fun hin => ?_)⟩
      have hbd := hsub i hin
      omega
    · have heq := hp b (by simp [hb]) ht hnmb hnf hne hse
      exact ⟨blk, heq.trans hb, fun _ _ => rfl⟩

/-! ## 3. `TypedCell` / `HeapRwBlock` -> `StructAt` & `readField?` Bridges -/

theorem TypedCell.to_structAt_empty {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema}
    (hok : StructLayoutOK tags schema)
    (htc : TypedCell tags m (.ptr b off) schema.ty) :
    StructAt tags m b off schema true FieldVals.empty := by
  rcases htc with ⟨b', off', blk, hptr, hb, hperm, hin, hal⟩
  cases hptr
  refine ⟨hok, ⟨blk, hb, fun _ => hperm, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
  · simpa [hok.sizeEq] using hin
  · simpa [hok.alignEq] using hal

theorem HeapRwBlock.to_structAt_empty {tags : TypeEnv} {m : Mem} {b : BlockId}
    {schema : StructSchema}
    (hok : StructLayoutOK tags schema)
    (hh : HeapRwBlock m b schema.size schema.align)
    (hdiv : ∀ blk, m.blocks b = some blk → schema.align ∣ blk.align) :
    StructAt tags m b 0 schema true FieldVals.empty := by
  rcases hh with ⟨blk, hb, _, hperm, hsz, _⟩
  refine ⟨hok, ⟨blk, hb, fun _ => hperm, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
  · simp [Mem.inBounds, hsz]
  · have hd : schema.align ∣ blk.baseAddr.toNat :=
      Nat.dvd_trans (hdiv blk hb) (Nat.dvd_of_mod_eq_zero blk.baseAligned)
    have hmod : blk.baseAddr.toNat % schema.align = 0 := Nat.mod_eq_zero_of_dvd hd
    simp [Mem.isAligned, hok.alignPos, hmod]

theorem HeapRwBlock.to_structAt_of_aligned {tags : TypeEnv} {m : Mem} {b : BlockId}
    {schema : StructSchema}
    (hok : StructLayoutOK tags schema)
    (hh : HeapRwBlock m b schema.size schema.align)
    (hal : ∀ blk, m.blocks b = some blk → Mem.isAligned blk 0 schema.align = true) :
    StructAt tags m b 0 schema true FieldVals.empty := by
  rcases hh with ⟨blk, hb, _, hperm, hsz, _⟩
  refine ⟨hok, ⟨blk, hb, fun _ => hperm, ?_, hal blk hb⟩, fun _ _ _ hv => by simp at hv⟩
  simp [Mem.inBounds, hsz]

theorem isAligned_8_of_readVal_ptr {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {el : CTy} {v : Val}
    (hb : m.blocks b = some blk)
    (hr : Sem.readVal tags m b 0 (.ptr el) = some v) :
    Mem.isAligned blk 0 8 = true := by
  unfold Sem.readVal at hr
  simp only [CTy.unqual, hb, bind, Option.bind] at hr
  cases hal : Mem.isAligned blk 0 8 with
  | false => simp [hal, guard] at hr
  | true => rfl

/-! ## 4. `ArgsWellTyped` Destructors (Arities 0–5) -/

theorem argsWellTyped_0 {prog : Prog} {args : List Val}
    (hawt : Zlib.Spec.ArgsWellTyped prog [] false args) :
    args = [] := by
  have hlen := hawt.1
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil] at hlen
  exact List.eq_nil_of_length_eq_zero hlen

theorem argsWellTyped_1 {prog : Prog} {t0 : CTy} {args : List Val}
    (hawt : Zlib.Spec.ArgsWellTyped prog [t0] false args) :
    ∃ a0, args = [a0] ∧ Zlib.Spec.ValHasCTy t0 a0 := by
  rcases hawt with ⟨hlen, hval, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton] at hlen
  cases args with
  | nil => simp at hlen
  | cons a0 rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have hv0 := hval 0 (by simp)
      simp only [List.getElem?_cons_zero, List.getElem_cons_zero] at hv0
      exact ⟨a0, rfl, hv0⟩

theorem argsWellTyped_2 {prog : Prog} {t0 t1 : CTy} {args : List Val}
    (hawt : Zlib.Spec.ArgsWellTyped prog [t0, t1] false args) :
    ∃ a0 a1, args = [a0, a1] ∧
      Zlib.Spec.ValHasCTy t0 a0 ∧ Zlib.Spec.ValHasCTy t1 a1 := by
  rcases hawt with ⟨hlen, hval, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hlen
  cases args with | nil => simp at hlen | cons a0 r0 =>
  cases r0 with | nil => simp at hlen | cons a1 r1 =>
  cases r1 with
  | cons _ _ => simp at hlen
  | nil =>
    have hv0 := hval 0 (by simp)
    have hv1 := hval 1 (by simp)
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hv0 hv1
    exact ⟨a0, a1, rfl, hv0, hv1⟩

theorem argsWellTyped_3 {prog : Prog} {t0 t1 t2 : CTy} {args : List Val}
    (hawt : Zlib.Spec.ArgsWellTyped prog [t0, t1, t2] false args) :
    ∃ a0 a1 a2, args = [a0, a1, a2] ∧
      Zlib.Spec.ValHasCTy t0 a0 ∧ Zlib.Spec.ValHasCTy t1 a1 ∧
      Zlib.Spec.ValHasCTy t2 a2 := by
  rcases hawt with ⟨hlen, hval, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hlen
  cases args with | nil => simp at hlen | cons a0 r0 =>
  cases r0 with | nil => simp at hlen | cons a1 r1 =>
  cases r1 with | nil => simp at hlen | cons a2 r2 =>
  cases r2 with
  | cons _ _ => simp at hlen
  | nil =>
    have hv0 := hval 0 (by simp)
    have hv1 := hval 1 (by simp)
    have hv2 := hval 2 (by simp)
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hv0 hv1 hv2
    exact ⟨a0, a1, a2, rfl, hv0, hv1, hv2⟩

theorem argsWellTyped_4 {prog : Prog} {t0 t1 t2 t3 : CTy} {args : List Val}
    (hawt : Zlib.Spec.ArgsWellTyped prog [t0, t1, t2, t3] false args) :
    ∃ a0 a1 a2 a3, args = [a0, a1, a2, a3] ∧
      Zlib.Spec.ValHasCTy t0 a0 ∧ Zlib.Spec.ValHasCTy t1 a1 ∧
      Zlib.Spec.ValHasCTy t2 a2 ∧ Zlib.Spec.ValHasCTy t3 a3 := by
  rcases hawt with ⟨hlen, hval, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hlen
  cases args with | nil => simp at hlen | cons a0 r0 =>
  cases r0 with | nil => simp at hlen | cons a1 r1 =>
  cases r1 with | nil => simp at hlen | cons a2 r2 =>
  cases r2 with | nil => simp at hlen | cons a3 r3 =>
  cases r3 with
  | cons _ _ => simp at hlen
  | nil =>
    have hv0 := hval 0 (by simp)
    have hv1 := hval 1 (by simp)
    have hv2 := hval 2 (by simp)
    have hv3 := hval 3 (by simp)
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hv0 hv1 hv2 hv3
    exact ⟨a0, a1, a2, a3, rfl, hv0, hv1, hv2, hv3⟩

theorem argsWellTyped_5 {prog : Prog} {t0 t1 t2 t3 t4 : CTy} {args : List Val}
    (hawt : Zlib.Spec.ArgsWellTyped prog [t0, t1, t2, t3, t4] false args) :
    ∃ a0 a1 a2 a3 a4, args = [a0, a1, a2, a3, a4] ∧
      Zlib.Spec.ValHasCTy t0 a0 ∧ Zlib.Spec.ValHasCTy t1 a1 ∧
      Zlib.Spec.ValHasCTy t2 a2 ∧ Zlib.Spec.ValHasCTy t3 a3 ∧
      Zlib.Spec.ValHasCTy t4 a4 := by
  rcases hawt with ⟨hlen, hval, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hlen
  cases args with | nil => simp at hlen | cons a0 r0 =>
  cases r0 with | nil => simp at hlen | cons a1 r1 =>
  cases r1 with | nil => simp at hlen | cons a2 r2 =>
  cases r2 with | nil => simp at hlen | cons a3 r3 =>
  cases r3 with | nil => simp at hlen | cons a4 r4 =>
  cases r4 with
  | cons _ _ => simp at hlen
  | nil =>
    have hv0 := hval 0 (by simp)
    have hv1 := hval 1 (by simp)
    have hv2 := hval 2 (by simp)
    have hv3 := hval 3 (by simp)
    have hv4 := hval 4 (by simp)
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hv0 hv1 hv2 hv3 hv4
    exact ⟨a0, a1, a2, a3, a4, rfl, hv0, hv1, hv2, hv3, hv4⟩

/-! ## 5. `ZlibInv` Witness Lookup & Update Combinators -/

theorem ZlibInv.lookup_gz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    {gb : BlockId} (hhas : gb ∈ v.gzFiles) :
    ∃ (streamWits : List ((BlockId × Int64) × StreamWit)) (gzWits : List GzWitness) (gw : GzWitness),
      streamWits.map (fun p => (p.1, p.2.kind)) = v.streams ∧
      gzWits.map GzWitness.gzBid = v.gzFiles ∧
      StreamsDisjoint v ∧
      (allOwnedList streamWits gzWits).Nodup ∧
      (∀ b, owned b ↔ b ∈ allOwnedList streamWits gzWits) ∧
      (∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ ¬ owned p.1.1 ∧
        (∀ ibw, p.2 = .inflateBack ibw → ¬ owned ibw.winBid)) ∧
      (∀ g ∈ gzWits, GzStateInv prog.tags gEnv m g) ∧
      gw ∈ gzWits ∧ gw.gzBid = gb ∧ GzStateInv prog.tags gEnv m gw ∧
      (∀ b ∈ gw.ownedList, owned b) ∧
      HeapBlocksFreshFromLib m0 os0 gw.ownedList := by
  rcases hinv with ⟨hbase, hall, hnon, hze, streamWits, gzWits,
    hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hmem_map : gb ∈ gzWits.map GzWitness.gzBid := hmg ▸ hhas
  rcases List.mem_map.mp hmem_map with ⟨gw, hgw_mem, hgw_bid⟩
  have hgw_inv : GzStateInv prog.tags gEnv m gw := hgz gw hgw_mem
  have hgw_own : ∀ b ∈ gw.ownedList, owned b := fun b hb =>
    (hown b).mpr (mem_allOwnedList_of_gz hgw_mem hb)
  have hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList := by
    intro b hb
    have hinv_full : ZlibInv prog gEnv m0 os0 v owned m os :=
      ⟨hbase, hall, hnon, hze, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
    have hnot := hinv_full.owned_heap_not_m0 (hgw_own b hb)
    exact ⟨hnot.2.1, hnot.2.2⟩
  exact ⟨streamWits, gzWits, gw, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hgw_mem, hgw_bid, hgw_inv, hgw_own, hfresh⟩

theorem ZlibInv.lookup_stream {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    {key : BlockId × Int64} {k : StreamKind} (hhas : (key, k) ∈ v.streams) :
    ∃ (streamWits : List ((BlockId × Int64) × StreamWit)) (gzWits : List GzWitness) (sw : StreamWit),
      streamWits.map (fun p => (p.1, p.2.kind)) = v.streams ∧
      gzWits.map GzWitness.gzBid = v.gzFiles ∧
      StreamsDisjoint v ∧
      (allOwnedList streamWits gzWits).Nodup ∧
      (∀ b, owned b ↔ b ∈ allOwnedList streamWits gzWits) ∧
      (∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ ¬ owned p.1.1 ∧
        (∀ ibw, p.2 = .inflateBack ibw → ¬ owned ibw.winBid)) ∧
      (∀ g ∈ gzWits, GzStateInv prog.tags gEnv m g) ∧
      (key, sw) ∈ streamWits ∧ sw.kind = k ∧
      StreamStateInv prog.tags gEnv m key k sw ∧ ¬ owned key.1 ∧
      (∀ b ∈ sw.ownedList, owned b) ∧
      HeapBlocksFreshFromLib m0 os0 sw.ownedList := by
  rcases hinv with ⟨hbase, hall, hnon, hze, streamWits, gzWits,
    hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hmem_map : (key, k) ∈ streamWits.map (fun p => (p.1, p.2.kind)) := hms ▸ hhas
  rcases List.mem_map.mp hmem_map with ⟨⟨key', sw⟩, hsw_mem, hpair⟩
  injection hpair with hsb hkind
  subst hsb
  have hsw_pair := hst (key', sw) hsw_mem
  have hsw_inv : StreamStateInv prog.tags gEnv m key' k sw := hkind ▸ hsw_pair.1
  have hsw_own : ∀ b ∈ sw.ownedList, owned b := fun b hb =>
    (hown b).mpr (mem_allOwnedList_of_stream hsw_mem hb)
  have hfresh : HeapBlocksFreshFromLib m0 os0 sw.ownedList := by
    intro b hb
    have hinv_full : ZlibInv prog gEnv m0 os0 v owned m os :=
      ⟨hbase, hall, hnon, hze, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
    have hnot := hinv_full.owned_heap_not_m0 (hsw_own b hb)
    exact ⟨hnot.2.1, hnot.2.2⟩
  exact ⟨streamWits, gzWits, sw, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw_mem, hkind, hsw_inv, hsw_pair.2.1, hsw_own, hfresh⟩

theorem ZlibInv.m0_blocks_disjoint_of_not_m0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (_hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    {b : BlockId} (hnot_m0 : (m0.blocks b).isNone = true) :
    ∀ x, (m0.blocks x).isSome = true → x ≠ b := by
  intro x hx heq
  subst heq
  cases hm : m0.blocks x <;> simp [hm] at hx hnot_m0

theorem ZlibInv.m0_blocks_disjoint_of_writable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) :
    ∀ x, (m0.blocks x).isSome = true → x ≠ os0.errnoBlk → x ≠ b := by
  intro x hx hne heq
  subst heq
  rcases Option.isSome_iff_exists.mp hx with ⟨m0blk, hm0x⟩
  have hro := hinv.2.2.1 x m0blk hm0x hne
  have heqm := hinv.1.roGlobals x hx hne
  rw [hb, hm0x] at heqm
  cases heqm
  rw [hrw] at hro
  cases hro.1

theorem ZlibInv.m0_blocks_disjoint_of_none {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    {b : BlockId} (hnone : m.blocks b = none) :
    ∀ x, (m0.blocks x).isSome = true → x ≠ os0.errnoBlk → x ≠ b := by
  intro x hx hne heq
  subst heq
  have heqm := hinv.1.roGlobals x hx hne
  rw [hnone] at heqm
  cases hm0 : m0.blocks x <;> simp [hm0] at hx heqm

theorem ZlibInv.roGlobals_preserved_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    (hro_unt : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)) :
    ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
  intro b blk hb hk hp
  obtain ⟨hnt, hnm, hnf, hse⟩ := hro_unt b blk hb hk hp
  have hne : b ≠ os.errnoBlk := by
    intro heq; subst heq
    obtain ⟨eblk, heblk, _, _, hperm, _⟩ := hinv.1.errnoValid
    rw [hb] at heblk; cases heblk; rw [hp] at hperm; cases hperm
  exact heff.2.2.2.2.1 b (by simp [hb]) hnt hnm hnf hne hse

theorem readable_of_memMutRange_separated {m m' : Mem} {b1 b2 : BlockId} {o1 : Int64}
    {n1 lo hi : Nat}
    (hr : Readable m (.ptr b1 o1) n1)
    (hmut : MemMutRange m m' b2 lo hi)
    (hdisj : b1 ≠ b2 ∨ n1 = 0 ∨ o1.toInt.toNat + n1 ≤ lo ∨ hi ≤ o1.toInt.toNat) :
    Readable m' (.ptr b1 o1) n1 := by
  rcases hr with ⟨_, _, blk, hptr, hb, hin, hbytes⟩
  cases hptr
  by_cases hbe : b1 = b2
  · subst hbe
    obtain ⟨blk', hb', hmeta, hby⟩ := hmut.2.2 blk hb
    refine ⟨b1, o1, blk', rfl, hb', by simpa [Mem.inBounds, hmeta.1] using hin, fun i hi_lt => ?_⟩
    rcases hdisj with hne | hz | hle | hge
    · exact absurd rfl hne
    · omega
    · rw [hby (o1.toInt.toNat + i) (Or.inl (by omega))]; exact hbytes i hi_lt
    · rw [hby (o1.toInt.toNat + i) (Or.inr (by omega))]; exact hbytes i hi_lt
  · exact ⟨b1, o1, blk, rfl, (hmut.2.1 b1 hbe).trans hb, hin, hbytes⟩

theorem writable_of_memMutRange_any {m m' : Mem} {b1 b2 : BlockId} {o1 : Int64}
    {n1 lo hi : Nat}
    (hw : Writable m (.ptr b1 o1) n1)
    (hmut : MemMutRange m m' b2 lo hi) :
    Writable m' (.ptr b1 o1) n1 := by
  rcases hw with ⟨_, _, blk, hptr, hb, hperm, hin⟩
  cases hptr
  by_cases hbe : b1 = b2
  · subst hbe
    obtain ⟨blk', hb', hmeta, _⟩ := hmut.2.2 blk hb
    exact ⟨b1, o1, blk', rfl, hb', hmeta.2.2.1.trans hperm, by simpa [Mem.inBounds, hmeta.1] using hin⟩
  · exact ⟨b1, o1, blk, rfl, (hmut.2.1 b1 hbe).trans hb, hperm, hin⟩

end Zlib.Proof
