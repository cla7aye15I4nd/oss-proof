import Zlib.Proof.Deflate.Api.Copy.Copy4

/-!
# `deflateCopy` failure path: memory bookkeeping (`Zlib.Proof.DeflateApiCopy5`)

`DCLive mc m cBid live` says that `m` equals `mc` outside `cBid` and the still-allocated buffers in
`live` (each `NULL` or a fresh heap block absent from `mc`), with `cBid` a live heap block.
`dcLive_of_chain` establishes it after the four allocations; `DCLive.free_head` steps it over one
`zcfree`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def DCLive (mc m : Mem) (cBid : BlockId) (live : List Val) : Prop :=
  (∃ blk, m.blocks cBid = some blk ∧ blk.kind = .heap) ∧ mc.blocks cBid = none ∧
  (∀ b, b ≠ cBid → (∀ v ∈ live, v ≠ .ptr b 0) → m.blocks b = mc.blocks b) ∧
  (∀ v ∈ live, ∀ b, v = .ptr b 0 →
    (∃ blk, m.blocks b = some blk ∧ blk.kind = .heap) ∧ mc.blocks b = none ∧ b ≠ cBid) ∧
  live.Pairwise (fun v w => ∀ b, v = .ptr b 0 → w ≠ .ptr b 0)

theorem zc_frame {m m' : Mem} {i s : BitVec 32} {rv : Val} (h : ZcallocPost m i s rv m') :
    ∀ b, rv ≠ .ptr b 0 → m'.blocks b = m.blocks b := by
  rcases h with ⟨_, _, hbl⟩ | ⟨bid, _, rfl, _, _, _, _, _, _, _, _, _, _, _, hoth⟩
  · exact fun b _ => hbl b
  · intro b hb; exact hoth b (fun e => hb (by rw [e]))

theorem zc_fresh {m m' : Mem} {i s : BitVec 32} {b : BlockId} (h : ZcallocPost m i s (.ptr b 0) m') :
    m.blocks b = none ∧ ∃ blk, m'.blocks b = some blk ∧ blk.kind = .heap := by
  rcases h with ⟨hbad, _⟩ | ⟨bid, blk, he, hnone, _, _, hsome, hk, _⟩
  · cases hbad
  · injection he with e; subst e; exact ⟨hnone, blk, hsome, hk⟩

theorem mmr_frame {m m' : Mem} {b : BlockId} {lo hi : Nat} (h : MemMutRange m m' b lo hi) :
    ∀ x, x ≠ b → m'.blocks x = m.blocks x := h.2.1

theorem mmr_meta {m m' : Mem} {b : BlockId} {lo hi : Nat} (h : MemMutRange m m' b lo hi) {blk : Block}
    (hb : m.blocks b = some blk) : ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind := by
  obtain ⟨blk', h', hm, _⟩ := h.2.2 blk hb
  exact ⟨blk', h', hm.2.2.2.1⟩

theorem zc_keep {m m' : Mem} {i s : BitVec 32} {rv : Val} (h : ZcallocPost m i s rv m') {x : BlockId} {blk : Block}
    (hx : m.blocks x = some blk) : m'.blocks x = some blk := by
  rw [zc_frame h x (fun e => by subst e; rw [(zc_fresh h).1] at hx; cases hx)]; exact hx

theorem DCLive.init {mc mcp : Mem} {cBid : BlockId} {cblk : Block}
    (hc_none : mc.blocks cBid = none) (hoth : ∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x)
    (hcb : mcp.blocks cBid = some cblk) (hck : cblk.kind = .heap) : DCLive mc mcp cBid [] :=
  ⟨⟨cblk, hcb, hck⟩, hc_none, fun b hb _ => hoth b hb, fun _ hv => absurd hv List.not_mem_nil, List.Pairwise.nil⟩

theorem DCLive.alloc {mc m a m' : Mem} {cBid : BlockId} {live : List Val} {i s : BitVec 32} {rv : Val} {lo hi : Nat}
    (hl : DCLive mc m cBid live) (hca : ZcallocPost m i s rv a) (hmut : MemMutRange a m' cBid lo hi) :
    DCLive mc m' cBid (rv :: live) := by
  obtain ⟨⟨cblk, hcb, hck⟩, hcn, hfr, hlv, hpw⟩ := hl
  have hcb_a := zc_keep hca hcb
  obtain ⟨cblk', hcb', hck'⟩ := mmr_meta hmut hcb_a
  refine ⟨⟨cblk', hcb', hck'.trans hck⟩, hcn, ?_, ?_, ?_⟩
  · intro b hb hnl
    rw [mmr_frame hmut b hb, zc_frame hca b (hnl rv (.head _))]
    exact hfr b hb (fun v hv => hnl v (.tail _ hv))
  · intro v hv b hvb
    rcases List.mem_cons.mp hv with rfl | hv'
    · subst hvb
      obtain ⟨hmn, blk, hab, habk⟩ := zc_fresh hca
      have hbc : b ≠ cBid := fun e => by subst e; rw [hcb] at hmn; cases hmn
      refine ⟨⟨blk, (mmr_frame hmut b hbc).trans hab, habk⟩, ?_, hbc⟩
      have hnl : ∀ w ∈ live, w ≠ .ptr b 0 := fun w hw hwb => by
        obtain ⟨⟨blk2, hb2, _⟩, _⟩ := hlv w hw b hwb
        rw [hb2] at hmn; cases hmn
      rw [← hfr b hbc hnl]; exact hmn
    · obtain ⟨⟨blk, hb, hk⟩, hmc, hbc⟩ := hlv v hv' b hvb
      exact ⟨⟨blk, (mmr_frame hmut b hbc).trans (zc_keep hca hb), hk⟩, hmc, hbc⟩
  · refine List.Pairwise.cons (fun w hw b hrv hwb => ?_) hpw
    obtain ⟨⟨blk2, hb2, _⟩, _⟩ := hlv w hw b hwb
    subst hrv
    rw [(zc_fresh hca).1] at hb2; cases hb2

theorem DCLive.free {mc m m' : Mem} {cBid : BlockId} {v : Val} {live : List Val}
    (hl : DCLive mc m cBid (v :: live))
    (hfp : (v = .null ∧ ROExt m m' ∧ ∀ b, m'.blocks b = m.blocks b) ∨
      (∃ b blk, v = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧ m.nextBlock ≤ m'.nextBlock ∧
        m'.blocks b = none ∧ ∀ b' ≠ b, m'.blocks b' = m.blocks b')) :
    DCLive mc m' cBid live := by
  obtain ⟨⟨cblk, hcb, hck⟩, hcn, hfr, hlv, hpw⟩ := hl
  rcases hfp with ⟨rfl, _, hbl⟩ | ⟨b, _, rfl, _, _, _, hnone, hoth⟩
  · refine ⟨⟨cblk, (hbl cBid).trans hcb, hck⟩, hcn, fun x hx hnl => (hbl x).trans (hfr x hx ?_),
      fun w hw c hwc => ?_, (List.pairwise_cons.mp hpw).2⟩
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
      · exact Val.noConfusion
      · exact hnl w hw'
    · obtain ⟨⟨blk, hb, hk⟩, h2, h3⟩ := hlv w (.tail _ hw) c hwc
      exact ⟨⟨blk, (hbl c).trans hb, hk⟩, h2, h3⟩
  · have hbc : b ≠ cBid := (hlv _ (.head _) b rfl).2.2
    refine ⟨⟨cblk, (hoth cBid (Ne.symm hbc)).trans hcb, hck⟩, hcn, fun x hx hnl => ?_, fun w hw c hwc => ?_,
      (List.pairwise_cons.mp hpw).2⟩
    · by_cases hxb : x = b
      · subst hxb; rw [hnone, (hlv _ (.head _) x rfl).2.1]
      · rw [hoth x hxb]
        refine hfr x hx (fun w hw => ?_)
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact fun e => hxb (by injection e with e1; exact e1.symm)
        · exact hnl w hw'
    · have hcb' : c ≠ b := fun e => by
        subst e; exact (List.pairwise_cons.mp hpw).1 w hw c rfl hwc
      obtain ⟨⟨blk, hb, hk⟩, h2, h3⟩ := hlv w (.tail _ hw) c hwc
      exact ⟨⟨blk, (hoth c hcb').trans hb, hk⟩, h2, h3⟩

theorem DCLive.free_last {mc m m' : Mem} {cBid : BlockId} (hl : DCLive mc m cBid [])
    (hnone : m'.blocks cBid = none) (hoth : ∀ b' ≠ cBid, m'.blocks b' = m.blocks b') :
    ∀ x, m'.blocks x = mc.blocks x := by
  obtain ⟨_, hcn, hfr, _, _⟩ := hl
  intro x
  by_cases hx : x = cBid
  · subst hx; rw [hnone, hcn]
  · rw [hoth x hx]; exact hfr x hx (fun _ h => by cases h)

end Zlib.Proof.DeflateApi
