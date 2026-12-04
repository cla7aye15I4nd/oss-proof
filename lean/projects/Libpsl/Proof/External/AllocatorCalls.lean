import Libpsl.Proof.External.Contracts
import VCGen.AutoCore
import VCGen.Call
import VCGen.LibcSpecs
import SepLogic
import SepLogic.Hoare

/-! A call summary for the project-specific glibc allocator relation. -/

namespace Libpsl.Proof.External

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen

private theorem or_str_ne_absurd {s a b c : String} (hor : s = a ∨ s = b)
    (heq : s = c) (h1 : c ≠ a) (h2 : c ≠ b) : False := by
  subst heq
  rcases hor with rfl | rfl <;> contradiction

local macro "close_ext_mismatch" : tactic =>
  `(tactic| all_goals (
      intro hfn _
      first
      | exact False.elim (or_str_ne_absurd ‹_ = "lseek" ∨ _ = "lseek64"› hfn
          (by decide) (by decide))
      | exact False.elim (or_str_ne_absurd ‹_ = "snprintf" ∨ _ = "vsnprintf"› hfn
          (by decide) (by decide))
      | exact absurd hfn (by decide)))

def MallocCallPre (m : Mem) (os : OSState) (args : List Val) : Prop :=
  (∃ n : BitVec 64, args = [.int .u64 n]) ∧
  ∃ blk, m.blocks os.errnoBlk = some blk ∧ blk.kind = .global ∧ blk.perm = .rw

def MallocCallPost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧
  FramePreserved m m' (fun b => b = os.errnoBlk ∨ m.nextBlock ≤ b) ∧
  (rv = .null ∨
    ∃ n : BitVec 64, ∃ bid : BlockId, ∃ blk : Block,
      args = [.int .u64 n] ∧ rv = .ptr bid 0 ∧
      m.nextBlock ≤ bid ∧ bid < m'.nextBlock ∧ m.blocks bid = none ∧
      m'.blocks bid = some blk ∧ blk.size = n.toNat ∧ blk.align = 16 ∧
      blk.perm = .rw ∧ blk.kind = .heap ∧ blk.baseAddr.toNat % 16 = 0)

private theorem errno_not_stack {mClean m : Mem} {os : OSState} {bs : List BlockId}
    (habs : ∀ b ∈ bs, mClean.blocks b = none)
    (hcell : ∃ blk, mClean.blocks os.errnoBlk = some blk ∧ blk.kind = .global)
    (_hstack : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (_hagree : ∀ b, b ∉ bs → m.blocks b = mClean.blocks b) : os.errnoBlk ∉ bs := by
  intro hmem
  obtain ⟨blk, hblk, _⟩ := hcell
  rw [habs _ hmem] at hblk
  cases hblk

private theorem alloc_frame_summary {m m' : Mem} {os : OSState} {bid : BlockId}
    (halloc : ∀ b, b ≠ bid → m'.blocks b = m.blocks b)
    (_hfresh : m.blocks bid = none)
    (hge : m.nextBlock ≤ bid) :
    FramePreserved m m' (fun b => b = os.errnoBlk ∨ m.nextBlock ≤ b) := by
  refine ⟨?_, ?_⟩
  · intro b hsome hnot
    have hne : b ≠ bid := by
      intro heq
      subst b
      exact hnot (Or.inr hge)
    exact halloc b hne
  · intro b blk hnone hsome hnot
    have hne : b ≠ bid := by
      intro heq
      subst b
      exact hnot (Or.inr hge)
    rw [halloc b hne, hnone] at hsome
    cases hsome

private theorem errno_failure_frame {m m' : Mem} {os : OSState}
    (hfail : Libpsl.External.AllocErrnoFailure m os m') :
    FramePreserved m m' (fun b => b = os.errnoBlk ∨ m.nextBlock ≤ b) := by
  rcases hfail with hsame | ⟨hwrite, hframe⟩
  · subst m'
    exact FramePreserved.refl m _
  · exact FramePreserved.mono (a1 := fun b => b = os.errnoBlk)
      (a2 := fun b => b = os.errnoBlk ∨ m.nextBlock ≤ b)
      (by intro b hb; exact Or.inl hb) hframe

private theorem extOk_malloc_inv {n : BitVec 64} {m : Mem} {os : OSState}
    {ret : Val} {m' : Mem} {os' : OSState}
    (hok : Libc.ExtOk "malloc" [.int .u64 n] m os ret m' os') :
    (ret = .null ∧ m' = m ∧ os' = os) ∨
    (∃ (n0 : Nat) (hsz : n0 < ptrDiffLimit) (base : UInt64)
      (hba : base.toNat % 16 = 0) (bid : BlockId),
      BitVec.ofNat 64 n0 = n ∧ ret = .ptr bid 0 ∧ os' = os ∧
      m.alloc n0 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba = (bid, m')) := by
  have h : ∀ {fn args mA osA retA mB osB}, Libc.ExtOk fn args mA osA retA mB osB →
      fn = "malloc" → args = [.int .u64 n] →
      (retA = .null ∧ mB = mA ∧ osB = osA) ∨
      (∃ (n0 : Nat) (hsz : n0 < ptrDiffLimit) (base : UInt64)
        (hba : base.toNat % 16 = 0) (bid : BlockId),
        BitVec.ofNat 64 n0 = n ∧ retA = .ptr bid 0 ∧ osB = osA ∧
        mA.alloc n0 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba = (bid, mB)) := by
    intro fn args mA osA retA mB osB hext
    cases hext
    case malloc_null _ => intro _ _; exact .inl ⟨rfl, rfl, rfl⟩
    case malloc_ok n0 hsz base hba bid halloc =>
      intro _ hargs
      injection hargs with hhead
      injection hhead with _ hbv
      exact .inr ⟨n0, hsz, base, hba, bid, hbv, rfl, rfl, halloc⟩
    close_ext_mismatch
  exact h hok rfl rfl

theorem mallocCallPost_of_MallocOk {m m' : Mem} {os os' : OSState}
    {args : List Val} {rv : Val}
    (hargs : ∃ n : BitVec 64, args = [.int .u64 n])
    (hok : Libpsl.External.MallocOk args m os rv m' os') :
    MallocCallPost m os args rv m' os' := by
  rcases hok with ⟨hos, hfail | hsuccess⟩
  · rcases hfail with ⟨rfl, hfail⟩
    rcases hfail with hsame | ⟨hwrite, hframe⟩
    · subst m'
      refine ⟨hos, Nat.le_refl _, FramePreserved.refl m _, Or.inl rfl⟩
    · refine ⟨hos, ?_, ?_, Or.inl rfl⟩
      · exact Nat.le_of_eq (C99.Proof.ExtLibc.writeErrno_nextBlock hwrite).symm
      · exact FramePreserved.mono (a1 := fun b => b = os.errnoBlk)
          (a2 := fun b => b = os.errnoBlk ∨ m.nextBlock ≤ b)
          (by intro b hb; exact Or.inl hb) hframe
  · rcases hsuccess with ⟨bid, off, rfl, hlib⟩
    rcases hargs with ⟨n, rfl⟩
    rcases extOk_malloc_inv hlib with ⟨hnull, hmEq, hosEq⟩ |
      ⟨n0, hsz, base, hba, bid0, hn, hret, hosEq, halloc⟩
    · cases hnull
    · have hret' : Val.ptr bid off = Val.ptr bid0 0 := hret
      injection hret' with hbidEq hoffEq
      subst bid off
      have hnt : n.toNat = n0 := bitVec64_toNat_of_lt hn hsz
      have hbid : bid0 = m.nextBlock := (congrArg Prod.fst halloc).symm
      subst bid0
      have hm' : m' = (m.alloc n0 16 .rw .heap base (fun _ => .undef)
          hsz (by decide) hba).2 := (congrArg Prod.snd halloc).symm
      subst m'
      refine ⟨hos, Nat.le_succ _, alloc_frame_summary ?_ ?_ (Nat.le_refl _),
        Or.inr ⟨n, m.nextBlock, _, rfl, rfl, Nat.le_refl _,
          Nat.lt_succ_self _, m.fresh _ (Nat.le_refl _), alloc_blocks_eq _ _ _ _ _ _ _ _ _ _,
          hnt.symm, rfl, rfl, rfl, hba⟩⟩
      · intro b hb
        exact alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hb
      · exact m.fresh _ (Nat.le_refl _)

/-- A terminating modular call spec for `malloc` under the initialized runtime's
live global errno cell. The errno guard is an internal execution invariant and
does not constrain the C API contract. -/
def mallocCallSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "malloc" = none)
    (hc : Libpsl.External.CoreLibcContracts ext) : CallSpec prog cfg ext := by
  refine {
    sym := "malloc"
    paramTys := [.int .u64]
    retTy := .ptr .void
    variadic := false
    pre := MallocCallPre
    post := MallocCallPost
    pre_mono := ?_
    post_stack := ?_
    post_drop := ?_
    sound := ?_
    sound_safe := ?_ }
  · intro mClean m os args bs hnext habs hagree hlt hstack hpre
    rcases hpre with ⟨hargs, ⟨blk, hblk, hkind, hperm⟩⟩
    have hnot : os.errnoBlk ∉ bs := by
      intro hm
      rw [habs _ hm] at hblk
      cases hblk
    exact ⟨hargs, blk, (hagree os.errnoBlk hnot).trans hblk, hkind, hperm⟩
  · intro mClean m m' os os' args rv bs hnext habs hagree hlt hstack hpre hpost
    rcases hpre.2 with ⟨gblk, hglobal, hkind, _⟩
    have hnot : os.errnoBlk ∉ bs := by
      intro hm
      rw [habs _ hm] at hglobal
      cases hglobal
    rcases hpost with ⟨hos, hle, hframe, hresult⟩
    refine ⟨hle, ?_, ?_⟩
    · intro b hb blk hbm hk
      have hbLt : b < m.nextBlock := hlt b hb
      have hbne : b ≠ os.errnoBlk := by intro heq; subst b; exact hnot hb
      have hbnot : ¬(b = os.errnoBlk ∨ m.nextBlock ≤ b) := by
        intro h; cases h with
        | inl heq => exact hbne heq
        | inr hge => exact (Nat.not_le_of_gt hbLt) hge
      have hsome : (m.blocks b).isSome := Option.isSome_iff_exists.mpr ⟨blk, hbm⟩
      have hsame := hframe.1 b hsome hbnot
      exact hsame ▸ hbm
    · intro b blk hbm hk
      by_cases hb : b ∈ bs
      · have hbLt := hlt b hb
        have hbnot : ¬(b = os.errnoBlk ∨ m.nextBlock ≤ b) := by
          intro h
          cases h with
          | inl heq => exact hnot (heq ▸ hb)
          | inr hge => exact (Nat.not_le_of_gt hbLt) hge
        have hsame := hframe.1 b (Option.isSome_iff_exists.mpr ⟨blk, hbm⟩) hbnot
        exact ⟨blk, hsame ▸ hbm, hk⟩
      · have hsame : m'.blocks b = m.blocks b := by
          have hbLt : b < m.nextBlock := Nat.lt_of_not_ge (by
            intro hge
            have hnone := m.fresh b hge
            rw [hnone] at hbm
            cases hbm)
          have hbne : b ≠ os.errnoBlk := by
            intro heq
            subst b
            have hg : m.blocks os.errnoBlk = some gblk := (hagree _ hb).trans hglobal
            have hs := hbm
            rw [hg] at hs
            injection hs with hblk
            subst blk
            rw [hkind] at hk
            cases hk
          have hbnot : ¬(b = os.errnoBlk ∨ m.nextBlock ≤ b) := by
            intro h; cases h with
            | inl heq => exact hbne heq
            | inr hge => exact (Nat.not_le_of_gt hbLt) hge
          exact hframe.1 b (Option.isSome_iff_exists.mpr ⟨blk, hbm⟩) hbnot
        exact ⟨blk, hsame ▸ hbm, hk⟩
  · intro mClean m mAfter os os' args rv bs hnext habs hagree hlt hstack hpre hpost
    rcases hpost with ⟨hos, hle, hframe, hresult⟩
    rcases hpre.2 with ⟨gblk, hglobal, hkind, _⟩
    have hnot : os.errnoBlk ∉ bs := by
      intro hm
      rw [habs _ hm] at hglobal
      cases hglobal
    refine ⟨hos, ?_, ?_, ?_⟩
    · rw [dropBlks_nextBlock]
      exact Nat.le_trans hnext hle
    · constructor
      · intro b hb hnotAllowed
        rcases Option.isSome_iff_exists.mp hb with ⟨blk, hbm⟩
        have hbelow : b < mClean.nextBlock := by
          by_cases hltClean : b < mClean.nextBlock
          · exact hltClean
          · exact False.elim (hnotAllowed (Or.inr (Nat.le_of_not_gt hltClean)))
        have hbne : b ≠ os.errnoBlk := by
          intro heq; subst b; exact hnotAllowed (Or.inl rfl)
        have hbStack : b ∉ bs := by
          intro hmem
          rw [habs b hmem] at hbm
          cases hbm
        rw [dropBlks_blocks_not_mem _ _ hbStack]
        have hbnot : ¬(b = os.errnoBlk ∨ m.nextBlock ≤ b) := by
          intro h; cases h with
          | inl heq => exact hbne heq
          | inr hge => exact (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hbelow hnext)) hge
        have hmb : m.blocks b = some blk := (hagree b hbStack).trans hbm
        have hsame := hframe.1 b (Option.isSome_iff_exists.mpr ⟨blk, hmb⟩) hbnot
        rw [hsame, hmb]
        exact hbm.symm
      · intro b blk hnone hsome hnotAllowed
        have hbStack : b ∉ bs := by
          intro hmem
          rw [dropBlks_blocks_mem _ _ hmem] at hsome
          cases hsome
        rw [dropBlks_blocks_not_mem _ _ hbStack] at hsome
        have hcleanM : m.blocks b = none := by rw [hagree b hbStack, hnone]
        have hbne : b ≠ os.errnoBlk := by
          intro heq; subst b; exact hnotAllowed (Or.inl rfl)
        have hbnot : ¬(b = os.errnoBlk ∨ m.nextBlock ≤ b) := by
          intro h; cases h with
          | inl heq => exact hbne heq
          | inr hge =>
            have hcleanGe : mClean.nextBlock ≤ b := Nat.le_trans hnext hge
            exact hnotAllowed (Or.inr hcleanGe)
        have hprior := hframe.2 b blk hcleanM hsome hbnot
        exact hprior
    · cases hresult with
      | inl hnull => exact Or.inl hnull
      | inr halloc =>
        rcases halloc with ⟨n, bid, blk, hargs, hrv, hge, hltBid, hnone, hsome,
          hsize, halign, hperm, hkind, hbase⟩
        have hnotStack : bid ∉ bs := by
          intro hm
          exact (Nat.not_lt_of_ge hge) (hlt bid hm)
        refine Or.inr ⟨n, bid, blk, hargs, hrv, Nat.le_trans hnext hge,
          by rw [dropBlks_nextBlock]; exact hltBid, mClean.fresh bid (Nat.le_trans hnext hge),
          ?_, hsize, halign, hperm, hkind, hbase⟩
        rw [dropBlks_blocks_not_mem _ _ hnotStack]
        exact hsome
  · intro s fnTy ptys argVals args fs ctx env blks m os k Q hd hsig hptys hco hpre hcont
    have hco' : coerceCallArgs m ptys false argVals = some args :=
      (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    rcases hpre with ⟨hargs, hcell⟩
    rcases hargs with ⟨n, rfl⟩
    let hout : Libpsl.External.MallocOk [.int .u64 n] m os .null m os :=
      ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    have hok : ext "malloc" [.int .u64 n] m os (.ok .null m os) :=
      (hc.malloc _ _ _ _).mpr hout
    have hno : ¬ ext "malloc" [.int .u64 n] m os .ub := by
      intro hub
      have hrel := (hc.malloc _ _ _ _).mp hub
      exact hrel ⟨.null, m, os, hout⟩
    apply WPTerm.of_call_ext hd hnfn hsig hco' ⟨.null, m, os, hok⟩ hno
    intro ret m' os' hout'
    have hmodel : Libpsl.External.MallocOk [.int .u64 n] m os ret m' os' :=
      (hc.malloc _ _ _ _).mp hout'
    exact hcont ret m' os' (mallocCallPost_of_MallocOk ⟨n, rfl⟩ hmodel)
  · intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hptys hco hpre hcont
    have hco' : coerceCallArgs m ptys false argVals = some args :=
      (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    rcases hpre with ⟨hargs, hcell⟩
    rcases hargs with ⟨n, rfl⟩
    let hout : Libpsl.External.MallocOk [.int .u64 n] m os .null m os :=
      ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    have hno : ¬ ext "malloc" [.int .u64 n] m os .ub := by
      intro hub
      have hrel := (hc.malloc _ _ _ _).mp hub
      exact hrel ⟨.null, m, os, hout⟩
    apply SafeUntil.of_call_ext hd hnfn hsig hco' hno
    intro ret m' os' hout'
    have hmodel : Libpsl.External.MallocOk [.int .u64 n] m os ret m' os' :=
      (hc.malloc _ _ _ _).mp hout'
    exact hcont ret m' os' (mallocCallPost_of_MallocOk ⟨n, rfl⟩ hmodel)

end Libpsl.Proof.External
