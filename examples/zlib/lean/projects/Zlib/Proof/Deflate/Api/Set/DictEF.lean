import Zlib.Proof.Deflate.Api.Set.DictPX
import Zlib.Proof.Deflate.Api.Set.DictEff

/-!
# `deflateSetDictionary`: the effect accumulated so far (`Zlib.Proof.DeflateApiSetDictEF`)

`sdEF os sb soff dw mA mB`: from `mA` to `mB` only the stream cell (`[soff, soff + 112)` of `sb`) and the owned
blocks of `dw` changed (no allocation, no free), and `sym_next` / `bi_valid` / `last_flush` and the stream's
`data_type` are unchanged. `sdEF_trans` / `sdEF_trans'` compose, `sdEF_fill` is one `fill_window` call.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- The state fields the function never writes and the rest predicate reads. -/
abbrev sdKeep : List String := ["sym_next", "bi_valid", "last_flush", "status"]

def sdEF (prog : Prog) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (mA mB : Mem) : Prop :=
  LocalEffect mA mB os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] (fun b => b ∈ dw.ownedList)
    (fun _ => False) (fun _ => False) ∧
  (∀ g ∈ sdKeep, readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" g =
    readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" g) ∧
  readField? prog.tags mB (.ptr sb soff) "z_stream_s" "data_type" =
    readField? prog.tags mA (.ptr sb soff) "z_stream_s" "data_type"

theorem sdEF_refl (prog : Prog) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (m : Mem) :
    sdEF prog os sb soff dw m m :=
  ⟨(LocalEffect.refl m os).mono (fun _ _ h => by obtain ⟨_, h, _⟩ := h; cases h)
    (fun _ h => by obtain ⟨_, h, _⟩ := h; cases h) (fun _ h => h.elim) (fun _ h => h), fun _ _ => rfl, rfl⟩

theorem sdEF_trans {prog : Prog} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {mA mB mC : Mem} {R2 : List (BlockId × Nat × Nat)} {M2 : BlockId → Prop}
    (h1 : sdEF prog os sb soff dw mA mB)
    (h2 : LocalEffect mB mC os os R2 M2 (fun _ => False) (fun _ => False))
    (hR : ∀ b i, InMutRanges R2 b i → b ∉ dw.ownedList →
      InMutRanges [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b i)
    (hRt : ∀ b, TouchesBlock R2 b → b ∉ dw.ownedList → TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b)
    (hM : ∀ b, M2 b → b ∈ dw.ownedList)
    (hex : ∀ b, (TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ b ∈ dw.ownedList) →
      (mA.blocks b).isSome = true)
    (hfld : ∀ g ∈ sdKeep, readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" g =
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" g)
    (hdt : readField? prog.tags mC (.ptr sb soff) "z_stream_s" "data_type" =
      readField? prog.tags mB (.ptr sb soff) "z_stream_s" "data_type") :
    sdEF prog os sb soff dw mA mC :=
  ⟨dapiE_trans h1.1 h2 hR hRt hM hex, fun g hg => (hfld g hg).trans (h1.2.1 g hg), hdt.trans h1.2.2⟩

theorem sdEF_trans' {prog : Prog} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {mA mB mC : Mem} (h1 : sdEF prog os sb soff dw mA mB) (h2 : sdEF prog os sb soff dw mB mC)
    (hex : ∀ b, (TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ b ∈ dw.ownedList) →
      (mA.blocks b).isSome = true) :
    sdEF prog os sb soff dw mA mC :=
  sdEF_trans h1 h2.1 (fun _ _ h _ => h) (fun _ h _ => h) (fun _ h => h) hex h2.2.1 h2.2.2

theorem sdEF_hex {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hw : DeflateWindowInv tags gEnv m (.ptr sb soff) dw) (htc : TypedCell tags m (.ptr sb soff) (.structTy "z_stream_s")) :
    ∀ b, (TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ b ∈ dw.ownedList) →
      (m.blocks b).isSome = true := by
  intro b hb
  rcases hb with ⟨r, hr, hrb⟩ | ho
  · simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨_, _, blk, hpt, hbm, _⟩ := htc
    cases hpt
    simp only at hrb
    subst hrb
    rw [hbm]; rfl
  · obtain ⟨blk, hbm, _⟩ := DeflateStateInvCore'.owned_heap hw.1 b ho
    rw [hbm]; rfl

set_option maxHeartbeats 8000000 in
theorem sdEF_fill {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hw : DeflateWindowInv prog.tags gEnv m (.ptr sb soff) dw)
    (hpo : FrozenFillWindowPost prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void m' os) :
    sdEF prog os sb soff dw m m' := by
  obtain ⟨⟨hbase, dwE, sbE, soffE, hargsE, hstrmE, hwinE, heff⟩, _⟩ := hpo
  obtain ⟨_, _, _, sP, strmP, sbB, soffB, dwB, _, _, _, _, _, _, hargsB, hspB, hstrmB, hwinB, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hfz, hfs, _⟩ := hbase
  have eE : dwE.stBid = dw.stBid := by
    have := (List.cons.inj hargsE).1; injection this with e; exact e.symm
  have := DeflateWitness.unique_of_alloc eE hwinE.1.toAllocInv hw.1.toAllocInv
  subst this
  have e1 := hstrmE
  rw [hw.1.2.2.2.2.2.2.2.1] at e1
  simp only [Option.some.injEq, Val.ptr.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  subst hstrmB
  have eB : sP = .ptr dwE.stBid 0 := (List.cons.inj hargsB).1.symm
  subst eB
  have eSt : dwB.stBid = dwE.stBid := by injection hspB with e; exact e.symm
  have := DeflateWitness.unique_of_alloc eSt hwinB.1.toAllocInv hw.1.toAllocInv
  subst this
  have e2 := hwinB.1.2.2.2.2.2.2.2.1
  rw [hw.1.2.2.2.2.2.2.2.1] at e2
  simp only [Option.some.injEq, Val.ptr.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  refine ⟨heff.mono (fun _ _ h => h) (fun _ h => h) (fun b hb => ?_) (fun _ h => h), fun g hg => ?_, ?_⟩
  · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false]
    rcases hb with h | h | h | h <;> simp [h]
  · simp only [sdKeep, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact hfs _ (by simp)
  · exact hfz "data_type" (by simp)

end Zlib.Proof.DeflateApi
