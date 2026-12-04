import Libpsl.External.Strings
import VCGen.AutoCore
import VCGen.Call
import VCGen.LibcSpecs

/-! Verified call adapter for the project model of `strcpy`. -/

namespace Libpsl.Proof.External

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen Libpsl.External.Strings

def StrcpyPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ bd : BlockId, ∃ bs : BlockId, ∃ od : Int64, ∃ so : Int64, ∃ bytes : List UInt8,
    args = [.ptr bd od, .ptr bs so] ∧
    CStringBytes m bs so = some bytes ∧
    Writable m (.ptr bd od) (bytes.length + 1) ∧
    (bd ≠ bs ∨ od.toInt + (bytes.length + 1 : Nat) ≤ so.toInt ∨
      so.toInt + (bytes.length + 1 : Nat) ≤ od.toInt)

def StrcpyPost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ bd : BlockId, ∃ bs : BlockId, ∃ od : Int64, ∃ so : Int64, ∃ bytes : List UInt8,
    args = [.ptr bd od, .ptr bs so] ∧ rv = .ptr bd od ∧ os' = os ∧
    CStringBytes m bs so = some bytes ∧ m.nextBlock ≤ m'.nextBlock ∧
    (∀ x, x ≠ bd → m'.blocks x = m.blocks x) ∧
    (∀ blk, m.blocks bd = some blk →
      ∃ blk', m'.blocks bd = some blk' ∧
        BlockWrittenAt blk blk' od ((bytes ++ [0]).map MemByte.byte))

private theorem strcpy_source_block {m : Mem} {b : BlockId} {off : Int64} {bytes : List UInt8}
    (h : CStringBytes m b off = some bytes) : ∃ blk, m.blocks b = some blk := by
  unfold CStringBytes at h
  cases hb : m.blocks b with
  | none => simp [Mem.strlenAt, hb] at h
  | some blk => exact ⟨blk, by simp⟩

private theorem strcpy_CStringBytes_of_blocks_eq {m1 m2 : Mem} {b : BlockId} {off : Int64}
    (heq : m1.blocks b = m2.blocks b) :
    CStringBytes m1 b off = CStringBytes m2 b off := by
  unfold CStringBytes
  rw [strlenAt_of_blocks_eq heq]
  cases m2.strlenAt b off with
  | none => rfl
  | some n => simp only [bind, Option.bind]; rw [readBytes_of_blocks_eq heq]

private theorem strcpy_frame_of_write {m m' : Mem} {bd : BlockId} {od : Int64}
    {bs : List MemByte} {blk : Block}
    (hbd : m.blocks bd = some blk)
    (hwrite : m.writeBytes bd od bs = some m') :
    FramePreserved m m' (fun b => b = bd) := by
  constructor
  · intro b hb hnot
    have hne : b ≠ bd := fun heq => hnot (heq ▸ rfl)
    exact writeBytes_blocks_ne hwrite hne
  · intro b other hnone hsome hnot
    have hne : b ≠ bd := fun heq => by
      subst b
      rw [hbd] at hnone
      cases hnone
    rw [writeBytes_blocks_ne hwrite hne] at hsome
    rw [hnone] at hsome
    cases hsome

private theorem strcpy_post_stack {mClean m m' : Mem} {os os' : OSState} {args : List Val}
    {rv : Val} (stackBlks : List BlockId)
    (habs : ∀ b ∈ stackBlks, mClean.blocks b = none)
    (hagree : ∀ b, b ∉ stackBlks → m.blocks b = mClean.blocks b)
    (hpre : StrcpyPre mClean os args)
    (hpost : StrcpyPost m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ stackBlks, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpost with ⟨bd, bsrc, od, so, bytes, hargs, _, _, hsrc, hle, hother, hwr⟩
  rcases hpre with ⟨bd0, bsrc0, od0, so0, bytes0, hargs0, hsrc0, hdst0, _⟩
  have hargsEq := hargs0.symm.trans hargs
  injection hargsEq with hfirst htail
  injection hfirst with hbdEq hoffD
  injection htail with hsecond hnil
  injection hsecond with hbsEq hoffS
  subst bd0 bsrc0 od0 so0
  have hsrcEq : CStringBytes m bsrc so = CStringBytes mClean bsrc so :=
    strcpy_CStringBytes_of_blocks_eq (by
      obtain ⟨blk, hblk⟩ := strcpy_source_block hsrc0
      have hn : bsrc ∉ stackBlks := by
        intro hm
        rw [habs bsrc hm] at hblk
        cases hblk
      exact hagree bsrc hn)
  rw [hsrcEq] at hsrc
  have hbytesEq : bytes = bytes0 := by rw [hsrc0] at hsrc; cases hsrc; rfl
  subst bytes0
  obtain ⟨blkS, hsrcBlk⟩ := strcpy_source_block hsrc0
  rcases hdst0 with ⟨bd1, od1, blkD, hptrD, hdstBlk, hpermD, hboundD⟩
  injection hptrD with hbdEq hoffEq
  subst bd1 od1
  have hsNot : bsrc ∉ stackBlks := by
    intro hs
    rw [habs bsrc hs] at hsrcBlk
    cases hsrcBlk
  have hdNot : bd ∉ stackBlks := by
    intro hd
    rw [habs bd hd] at hdstBlk
    cases hdstBlk
  refine ⟨hle, ?_, ?_⟩
  · intro b hb blk hbm hstack
    have hne : b ≠ bd := fun heq => hdNot (heq ▸ hb)
    rw [hother b hne]
    exact hbm
  · intro b blk hbm hstack
    by_cases hbd : b = bd
    · subst b
      obtain ⟨blk', hblk', hmeta, _⟩ := hwr blk hbm
      exact ⟨blk', hblk', hmeta.2.2.2.1 ▸ hstack⟩
    · rw [hother b hbd]
      exact ⟨blk, hbm, hstack⟩

private theorem strcpy_post_drop {mClean m mAfter : Mem} {os os' : OSState}
    {args : List Val} {rv : Val} (stackBlks : List BlockId)
    (hnext : mClean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ stackBlks, mClean.blocks b = none)
    (hagree : ∀ b, b ∉ stackBlks → m.blocks b = mClean.blocks b)
    (hpre : StrcpyPre mClean os args)
    (hpost : StrcpyPost m os args rv mAfter os') :
    StrcpyPost mClean os args rv (dropBlks mAfter stackBlks) os' := by
  rcases hpost with ⟨bd, bsrc, od, so, bytes, hargs, hrv, hos, hsrc, hle, hother, hwr⟩
  rcases hpre with ⟨bd0, bsrc0, od0, so0, bytes0, hargs0, hsrc0, hdst0, _⟩
  have hargsEq := hargs0.symm.trans hargs
  injection hargsEq with hfirst htail
  injection hfirst with hbdEq hoffD
  injection htail with hsecond hnil
  injection hsecond with hbsEq hoffS
  subst bd0 bsrc0 od0 so0
  have hsrcEq : CStringBytes m bsrc so = CStringBytes mClean bsrc so :=
    strcpy_CStringBytes_of_blocks_eq (by
      obtain ⟨blk, hblk⟩ := strcpy_source_block hsrc0
      have hn : bsrc ∉ stackBlks := by
        intro hm
        rw [habs bsrc hm] at hblk
        cases hblk
      exact hagree bsrc hn)
  rw [hsrcEq] at hsrc
  have hbytesEq : bytes = bytes0 := by rw [hsrc0] at hsrc; cases hsrc; rfl
  subst bytes0
  obtain ⟨blkS, hsrcBlk⟩ := strcpy_source_block hsrc0
  rcases hdst0 with ⟨bd1, od1, blkD, hptrD, hdstBlk, hpermD, hboundD⟩
  have hbdEq : bd1 = bd := by
    have hEq : bd = bd1 := by injection hptrD
    exact hEq.symm
  have hodEq : od1 = od := by
    have hEq : od = od1 := by injection hptrD
    exact hEq.symm
  subst bd1 od1
  have hsNot : bsrc ∉ stackBlks := by
    intro hs
    rw [habs bsrc hs] at hsrcBlk
    cases hsrcBlk
  have hdNot : bd ∉ stackBlks := by
    intro hd
    rw [habs bd hd] at hdstBlk
    cases hdstBlk
  refine ⟨bd, bsrc, od, so, bytes, hargs, hrv, hos, hsrc0,
    by rw [dropBlks_nextBlock]; exact Nat.le_trans hnext hle, ?_, ?_⟩
  · intro b hne
    by_cases hm : b ∈ stackBlks
    · rw [dropBlks_blocks_mem _ _ hm, habs b hm]
    · rw [dropBlks_blocks_not_mem _ _ hm, hother b hne, hagree b hm]
  · intro blk hblk
    obtain ⟨blk', hblk', hmeta⟩ := hwr blk
      ((hagree bd hdNot).trans hblk)
    exact ⟨blk', by rw [dropBlks_blocks_not_mem _ _ hdNot]; exact hblk', hmeta⟩

private theorem strcpy_step_post {args : List Val} {m : Mem} {os : OSState}
    {rv : Val} {m' : Mem} {os' : OSState}
    (hstep : StrcpyStep args m os rv m' os') : StrcpyPost m os args rv m' os' := by
  cases hstep with
  | copy bd bs od so bytes m0 m1 os0 hs hw hdis hwrite hframe =>
    obtain ⟨hnext, hother, hlen, blk0, blk1, hb0, hperm, hbounds, hb1, hmeta⟩ :=
      writeBytes_spec hwrite
    refine ⟨bd, bs, od, so, bytes, rfl, rfl, rfl, hs,
      Nat.le_of_eq hnext.symm, hother, ?_⟩
    intro blk hb
    rw [hb] at hb0
    cases hb0
    exact ⟨blk1, hb1, hmeta⟩

/-- A terminating modular call spec for `strcpy`, derived from the fixed
byte-level outcome relation rather than the machine libc handler. -/
def strcpyCallSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "strcpy" = none)
    (hc : Libpsl.External.Strings.StringsContracts ext) : CallSpec prog cfg ext := by
  refine {
    sym := "strcpy"
    paramTys := [.ptr (.int .i8), .ptr (.const_ (.int .i8))]
    retTy := .ptr (.int .i8)
    variadic := false
    pre := StrcpyPre
    post := StrcpyPost
    pre_mono := ?_
    post_stack := ?_
    post_drop := ?_
    sound := ?_
    sound_safe := ?_ }
  · intro mClean m os args stackBlks hnext habs hagree hlt hstack hpre
    rcases hpre with ⟨bd, bsrc, od, so, bytes, hargs, hsrc, hdst, hdis⟩
    obtain ⟨blkS, hsrcBlk⟩ := strcpy_source_block hsrc
    rcases hdst with ⟨bd1, od1, blkD, hptrD, hdstBlk, hperm, hbound⟩
    injection hptrD with hbdEq hoffEq
    subst bd1 od1
    have hsNot : bsrc ∉ stackBlks := by
      intro hs
      rw [habs bsrc hs] at hsrcBlk
      cases hsrcBlk
    have hdNot : bd ∉ stackBlks := by
      intro hd
      rw [habs bd hd] at hdstBlk
      cases hdstBlk
    exact ⟨bd, bsrc, od, so, bytes, hargs,
      by rw [strcpy_CStringBytes_of_blocks_eq (hagree bsrc hsNot)]; exact hsrc,
      ⟨bd, od, blkD, rfl, (hagree bd hdNot).trans hdstBlk, hperm, hbound⟩, hdis⟩
  · intro mClean m m' os os' args rv stackBlks hnext habs hagree hlt hstack hpre hpost
    exact strcpy_post_stack stackBlks habs hagree hpre hpost
  · intro mClean m mAfter os os' args rv stackBlks hnext habs hagree hlt hstack hpre hpost
    exact strcpy_post_drop stackBlks hnext habs hagree hpre hpost
  · intro s fnTy ptys argVals args fs ctx env blks m os k Q hd hsig hptys hco hpre hcont
    have hco' : coerceCallArgs m ptys false argVals =
        some args := (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    rcases hpre with ⟨bd, bsrc, od, so, bytes, hargs, hsrc, hdst, hdis⟩
    subst args
    rcases hdst with ⟨bd1, od1, blkD, hptrD, hbd, hperm, hin⟩
    injection hptrD with hbdEq hoffEq
    subst bd1 od1
    have hdstOrig : Writable m (.ptr bd od) (bytes.length + 1) :=
      ⟨bd, od, blkD, rfl, hbd, hperm, hin⟩
    obtain ⟨m0, hwrite⟩ := writeBytes_eq_some
      (bs := (bytes ++ [0]).map MemByte.byte) hbd hperm (by simpa using hin)
    have hframe := strcpy_frame_of_write hbd hwrite
    have hstep : StrcpyStep [.ptr bd od, .ptr bsrc so] m os
        (.ptr bd od) m0 os :=
      .copy bd bsrc od so bytes m m0 os hsrc hdstOrig hdis hwrite hframe
    have hok : ext "strcpy" [.ptr bd od, .ptr bsrc so] m os
        (.ok (.ptr bd od) m0 os) := by
      apply (hc.strcpy _ _ _ _).mpr
      simpa [StringOutcome] using hstep
    have hno : ¬ ext "strcpy" [.ptr bd od, .ptr bsrc so] m os .ub := by
      intro hub
      have hu := (hc.strcpy _ _ _ _).mp hub
      have hu' : ¬ ∃ ret m' os', StrcpyStep [.ptr bd od, .ptr bsrc so] m os ret m' os' := by
        simpa [StringOutcome] using hu
      exact hu' ⟨.ptr bd od, m0, os, hstep⟩
    apply WPTerm.of_call_ext hd hnfn hsig hco' ⟨_, _, _, hok⟩ hno
    intro ret m1 os1 hout
    have hrel : StrcpyStep [.ptr bd od, .ptr bsrc so] m os ret m1 os1 := by
      simpa [StringOutcome] using
        (hc.strcpy [.ptr bd od, .ptr bsrc so] m os (.ok ret m1 os1)).mp hout
    have hpost' := strcpy_step_post hrel
    exact hcont ret m1 os1 hpost'
  · intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hptys hco hpre hcont
    have hco' : coerceCallArgs m ptys false argVals =
        some args := (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    rcases hpre with ⟨bd, bsrc, od, so, bytes, hargs, hsrc, hdst, hdis⟩
    subst args
    rcases hdst with ⟨bd1, od1, blkD, hptrD, hbd, hperm, hin⟩
    injection hptrD with hbdEq hoffEq
    subst bd1 od1
    have hdstOrig : Writable m (.ptr bd od) (bytes.length + 1) :=
      ⟨bd, od, blkD, rfl, hbd, hperm, hin⟩
    obtain ⟨m0, hwrite⟩ := writeBytes_eq_some
      (bs := (bytes ++ [0]).map MemByte.byte) hbd hperm (by simpa using hin)
    have hframe := strcpy_frame_of_write hbd hwrite
    have hstep : StrcpyStep [.ptr bd od, .ptr bsrc so] m os
        (.ptr bd od) m0 os :=
      .copy bd bsrc od so bytes m m0 os hsrc hdstOrig hdis hwrite hframe
    have hok : ext "strcpy" [.ptr bd od, .ptr bsrc so] m os
        (.ok (.ptr bd od) m0 os) := by
      apply (hc.strcpy _ _ _ _).mpr
      simpa [StringOutcome] using hstep
    have hno : ¬ ext "strcpy" [.ptr bd od, .ptr bsrc so] m os .ub := by
      intro hub
      have hu := (hc.strcpy _ _ _ _).mp hub
      have hu' : ¬ ∃ ret m' os', StrcpyStep [.ptr bd od, .ptr bsrc so] m os ret m' os' := by
        simpa [StringOutcome] using hu
      exact hu' ⟨.ptr bd od, m0, os, hstep⟩
    apply SafeUntil.of_call_ext hd hnfn hsig hco' hno
    intro ret m1 os1 hout
    have hrel : StrcpyStep [.ptr bd od, .ptr bsrc so] m os ret m1 os1 := by
      simpa [StringOutcome] using
        (hc.strcpy [.ptr bd od, .ptr bsrc so] m os (.ok ret m1 os1)).mp hout
    have hpost' := strcpy_step_post hrel
    exact hcont ret m1 os1 hpost'

end Libpsl.Proof.External
