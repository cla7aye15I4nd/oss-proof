import Zlib.Proof.InflateMainG33W
import Zlib.Proof.InflateMainG33R0

/-!
# `Zlib.Proof.InflateMainG33P` — the allocation case of G33 with the tail footprint recorded

`IfPostQW` (InflateMainG33W) records only the facts the two tail statements read, so the final
post cannot be rebuilt from it (no `InflateStateInv` at the new witness, no byte preservation of
the stream and state blocks).  `IfTailE ctx mF m` records the tail's footprint relative to the
memory `mF` before the tail: blocks other than the stream / state block unchanged, new blocks
read-only literals, the stream block changed only in `[soff+88, soff+112)` (`data_type`,
`adler`), the state block only in `[40, 56)` (`check`, `total`).  It is closed under the three
tail steps, so `IfPostQW ∧ IfTailE` is again an `IfTailI` instance, and `IfG33Alloc` follows
from the post obligation `IfG33PostE` (premise `IfTailE` instead of nothing).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- Block `b` keeps its metadata and its bytes outside `[lo, hi)`. -/
def IfByteEqOut (m m' : Mem) (b : BlockId) (lo hi : Nat) : Prop :=
  ∀ blk, m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧ ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i

theorem IfByteEqOut.refl (m : Mem) (b : BlockId) (lo hi : Nat) : IfByteEqOut m m b lo hi :=
  fun blk hb => ⟨blk, hb, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem IfByteEqOut.eq {m m' m'' : Mem} {b : BlockId} {lo hi : Nat} (h : IfByteEqOut m m' b lo hi)
    (he : m''.blocks b = m'.blocks b) : IfByteEqOut m m'' b lo hi := by
  intro blk hb
  obtain ⟨blk', hb', hm, hby⟩ := h blk hb
  exact ⟨blk', he.trans hb', hm, hby⟩

theorem IfByteEqOut.mut {m m' m'' : Mem} {b : BlockId} {lo hi lo' hi' : Nat} (h : IfByteEqOut m m' b lo hi)
    (hmut : MemMutRange m' m'' b lo' hi') (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : IfByteEqOut m m'' b lo hi := by
  intro blk hb
  obtain ⟨blk', hb', ⟨a1, a2, a3, a4, a5⟩, hby⟩ := h blk hb
  obtain ⟨blk'', hb'', ⟨c1, c2, c3, c4, c5⟩, hby'⟩ := hmut.2.2 blk' hb'
  refine ⟨blk'', hb'', ⟨c1.trans a1, c2.trans a2, c3.trans a3, c4.trans a4, c5.trans a5⟩, fun i hi_ => ?_⟩
  rw [hby' i (by omega), hby i hi_]

/-- The tail's footprint relative to `mF`. -/
structure IfTailE (ctx : IfCtx) (mF m : Mem) : Prop where
  nb : mF.nextBlock ≤ m.nextBlock
  other : ∀ b, (mF.blocks b).isSome = true → b ≠ ctx.sb → b ≠ ctx.iw.stBid → m.blocks b = mF.blocks b
  new : ∀ b blk, mF.blocks b = none → m.blocks b = some blk →
    blk.kind = .global ∧ blk.perm = .ro ∧ mF.nextBlock ≤ b
  sbe : IfByteEqOut mF m ctx.sb (ctx.soff.toInt.toNat + 88) (ctx.soff.toInt.toNat + 112)
  ste : IfByteEqOut mF m ctx.iw.stBid 40 56
  /-- `InflateStateInv` at any witness on the state block survives the tail. -/
  invT : ∀ w : Option BlockId, ctx.sb ∉ (⟨ctx.iw.stBid, w⟩ : InflateWitness).ownedList →
    InflateStateInv ctx.prog.tags ctx.gEnv mF ctx.strm ⟨ctx.iw.stBid, w⟩ →
    InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ⟨ctx.iw.stBid, w⟩

theorem IfTailE.refl (ctx : IfCtx) (m : Mem) : IfTailE ctx m m :=
  ⟨Nat.le_refl _, fun _ _ _ _ => rfl, (fun b blk hn hs => by rw [hn] at hs; cases hs),
    IfByteEqOut.refl _ _ _ _, IfByteEqOut.refl _ _ _ _, fun _ _ h => h⟩

theorem IfTailE.ro {ctx : IfCtx} {mF m m' : Mem} (h : IfTailE ctx mF m) (hro : ROExt m m')
    (hsbm : (m.blocks ctx.sb).isSome = true) :
    IfTailE ctx mF m' := by
  have hpres : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b := by
    intro b hs; rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro.2.1 b (mem_lt_nextBlock hb)
  refine ⟨Nat.le_trans h.nb hro.1, fun b hs h1 h2 => ?_, fun b blk hn hs => ?_,
    fun blk hb => ?_, fun blk hb => ?_,
    fun w hw hi => InflateStateInv.roExt rfl hsbm hro (h.invT w hw hi)⟩
  · have he := h.other b hs h1 h2
    exact (hpres b (by rw [he]; exact hs)).trans he
  · by_cases hlt : b < m.nextBlock
    · rw [hro.2.1 b hlt] at hs; exact h.new b blk hn hs
    · have hk := hro.2.2 b blk (Nat.le_of_not_lt hlt) hs
      exact ⟨hk.1, hk.2, Nat.le_trans h.nb (Nat.le_of_not_lt hlt)⟩
  · obtain ⟨blk', hb', hm, hby⟩ := h.sbe blk hb
    exact ⟨blk', (hpres _ (by rw [hb']; rfl)).trans hb', hm, hby⟩
  · obtain ⟨blk', hb', hm, hby⟩ := h.ste blk hb
    exact ⟨blk', (hpres _ (by rw [hb']; rfl)).trans hb', hm, hby⟩

theorem IfTailE.st {ctx : IfCtx} {mF m m' : Mem} {lo hi : Nat} (h : IfTailE ctx mF m)
    (hF : (mF.blocks ctx.iw.stBid).isSome = true)
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi) (hlo : 40 ≤ lo) (hhi : hi ≤ 56)
    (hck : ∃ c, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c)
    (htot : ∃ t, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t) :
    IfTailE ctx mF m' := by
  refine ⟨Nat.le_trans h.nb hmut.1, fun b hs h1 h2 => (hmut.2.1 b h2).trans (h.other b hs h1 h2),
    fun b blk hn hs => ?_, h.sbe.eq (hmut.2.1 _ ctx.sb_ne_st), h.ste.mut hmut hlo hhi,
    fun w hw hi => ifr_inv_of_ckW (h.invT w hw hi) hmut hlo hhi hck htot⟩
  by_cases hb : b = ctx.iw.stBid
  · subst hb; rw [hn] at hF; cases hF
  · rw [hmut.2.1 b hb] at hs; exact h.new b blk hn hs

theorem IfTailE.sbHi {ctx : IfCtx} {mF m m' : Mem} {lo hi : Nat} (h : IfTailE ctx mF m)
    (hF : (mF.blocks ctx.sb).isSome = true)
    (hmut : MemMutRange m m' ctx.sb lo hi) (hlo : ctx.soff.toInt.toNat + 88 ≤ lo)
    (hhi : hi ≤ ctx.soff.toInt.toNat + 112)
    (hsblk : ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧ 0 ≤ ctx.soff.toInt ∧
      ctx.soff.toInt.toNat + 112 ≤ sblk.size) : IfTailE ctx mF m' := by
  refine ⟨Nat.le_trans h.nb hmut.1, fun b hs h1 h2 => (hmut.2.1 b h1).trans (h.other b hs h1 h2),
    fun b blk hn hs => ?_, h.sbe.mut hmut hlo hhi, h.ste.eq (hmut.2.1 _ (Ne.symm ctx.sb_ne_st)),
    fun w hw hi => ifr_inv_strm_hi hw (h.invT w hw hi) hmut hsblk hlo⟩
  by_cases hb : b = ctx.sb
  · subst hb; rw [hn] at hF; cases hF
  · rw [hmut.2.1 b hb] at hs; exact h.new b blk hn hs

/-- `IfPostQW ∧ IfTailE` satisfies the tail interface. -/
theorem ifTailI_postQWE (ctx : IfCtx) (rv : IfRegs) (iw' : InflateWitness) (mF : Mem) (os : OSState)
    (hsbF : (mF.blocks ctx.sb).isSome = true) (hstF : (mF.blocks ctx.iw.stBid).isSome = true) :
    IfTailI ctx rv os (fun m => IfPostQW ctx rv iw' mF m os ∧ IfTailE ctx mF m) where
  os_eq hq := (ifTailI_postQW ctx rv iw' mF os).os_eq hq.1
  lib hq := (ifTailI_postQW ctx rv iw' mF os).lib hq.1
  sbb hq := (ifTailI_postQW ctx rv iw' mF os).sbb hq.1
  sbal hq := (ifTailI_postQW ctx rv iw' mF os).sbal hq.1
  stm hq := (ifTailI_postQW ctx rv iw' mF os).stm hq.1
  rdck hq := (ifTailI_postQW ctx rv iw' mF os).rdck hq.1
  rdtot hq := (ifTailI_postQW ctx rv iw' mF os).rdtot hq.1
  rdwrap hq := (ifTailI_postQW ctx rv iw' mF os).rdwrap hq.1
  rdflags hq := (ifTailI_postQW ctx rv iw' mF os).rdflags hq.1
  rdbits hq := (ifTailI_postQW ctx rv iw' mF os).rdbits hq.1
  rdlast hq := (ifTailI_postQW ctx rv iw' mF os).rdlast hq.1
  rdmode hq := (ifTailI_postQW ctx rv iw' mF os).rdmode hq.1
  rno hq := (ifTailI_postQW ctx rv iw' mF os).rno hq.1
  ob hq := (ifTailI_postQW ctx rv iw' mF os).ob hq.1
  acc hq := (ifTailI_postQW ctx rv iw' mF os).acc hq.1
  ro hq hro := ⟨(ifTailI_postQW ctx rv iw' mF os).ro hq.1 hro,
    hq.2.ro hro (by obtain ⟨sblk, hsb, _⟩ := hq.1.sbb; rw [hsb]; rfl)⟩
  st hq hmut hlo hhi hck htot :=
    ⟨(ifTailI_postQW ctx rv iw' mF os).st hq.1 hmut hlo hhi hck htot, hq.2.st hstF hmut hlo hhi hck htot⟩
  sbHi hq hmut hlo hhi hacc :=
    ⟨(ifTailI_postQW ctx rv iw' mF os).sbHi hq.1 hmut hlo hhi hacc, hq.2.sbHi hsbF hmut hlo hhi hq.1.sbb⟩

/-- G33's allocation case, given the final post at the new witness, from the tail state and its
footprint relative to `mF` (all premises of `IfG33Alloc` except the continuation). -/
def IfG33PostE (ctx : IfCtx) : Prop :=
  ∀ (kp : ContPost), IfRetKG ctx kp →
    ∀ s rv sf sv m' os' mF (wb : BlockId) (iw' : InflateWitness) (m'' : Mem),
      (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      IfWinCond ctx rv (restoreFields rv sf) →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win? = none →
      iw'.stBid = ctx.iw.stBid → iw'.win? = some wb → (s.mem.blocks wb).isNone = true →
      InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm iw' →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      IfMsgStrE ctx s.mem →
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) →
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b) →
      IfPostQW ctx rv iw' mF m'' os' → IfTailE ctx mF m'' → IfPostDirect ctx kp rv m'' os'

theorem ifg33_alloc_ofE {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hgS : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b))
    (hpost : IfG33PostE ctx) : IfG33Alloc ctx strict := by
  intro kp hR s rv sf sv m' os' mF wb iw' hhd hc hok hinv hmsg hres hlf hwc hpo hw hst hwb hnone hinvw
    hch hr1 hr2 hr3 J hJ
  obtain ⟨hstr, hacc, hhead, hout⟩ := hgS s rv sf sv hc
  have q0 := ifq_start hc hinv hmsg hres hlf.2.2 hstr hacc hhead hout
  have hch' := hch
  obtain ⟨m1, m2, h1, h2, h3⟩ := hch'
  have qW := ifw_entry q0 hpo hw hst hinvw h1 h2 h3 hr1 hr2 hr3
  have hsbF : (mF.blocks ctx.sb).isSome = true := by
    obtain ⟨sblk, hsb, _⟩ := qW.sbb; rw [hsb]; rfl
  have hstF : (mF.blocks ctx.iw.stBid).isSome = true := by
    obtain ⟨stblk, hstb, _⟩ := qW.stm; rw [hstb]; rfl
  exact ifmI_hvc (kp := kp) (ifm_crcC ctx strict) (ifm_adlC ctx strict) hbud s rv sf sv mF os'
    (ifTailI_postQWE ctx rv iw' mF os' hsbF hstF) hc hok ⟨qW, IfTailE.refl ctx mF⟩ J
    (fun m'' hq => hJ m'' (Or.inr (hpost kp hR s rv sf sv m' os' mF wb iw' m'' hhd hc hok hinv hmsg hres hlf
      hwc hpo hw hst hwb hnone hinvw hch hr1 hr2 hr3 hstr hacc hout hq.1 hq.2)))

end Zlib.Proof.InflateMain
