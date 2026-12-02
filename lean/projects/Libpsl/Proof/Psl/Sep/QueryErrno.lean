import Libpsl.Proof.Psl.Sep.ErrnoSlot

/-!
# Unconditional Domain-Query Safety with Owned `ErrnoSlot` (`Libpsl.Proof.Psl.Sep.QueryErrno`)

Eliminates `hdomNe`, `hhostNe`, `hcookNe`, and `EntryLabelsDisjoint` from all 5 public domain-query
APIs (`psl_is_public_suffix`, `psl_is_public_suffix2`, `psl_unregistrable_domain`,
`psl_registrable_domain`, `psl_is_cookie_domain_acceptable`) under `RuntimeContracts` +
`ErrnoGlobal4 view.errnoBlock m`, reusing all 40 pure callees from `psl_all47_runtime_tableValid`
via `c_call_lend` and `queryCtxOk_with_errnoSlot`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.Psl Libpsl.External
open Libpsl.PslSafety
open scoped SepLogic.Stepper

/-! ## 1. `ExactErrno`, `QueryStr`, `QueryCtxInvErrno`, and `SafeN` Rules -/

/-- Exact ownership of the errno block at a known concrete `Block` value `eblk`. -/
def ExactErrno (eBlk : BlockId) (eblk : Block) (h : PMem) : Prop :=
  h = PMem.single eBlk eblk

theorem isBlock_exactErrno {eBlk : BlockId} {eblk : Block} :
    IsBlock eBlk (ExactErrno eBlk eblk) := fun _ h => ⟨eblk, h⟩

theorem exactErrno_to_errnoSlot {eBlk : BlockId} {eblk0 eblk : Block} {h : PMem}
    (hst : ErrnoStateBlk eblk0 eblk) (he : ExactErrno eBlk eblk h) :
    ErrnoSlot eBlk eblk0 h := ⟨eblk, he, hst⟩

theorem exactErrno_to_errnoSlot_self {eBlk : BlockId} {eblk : Block} {h : PMem}
    (hk : eblk.kind = .global) (hp : eblk.perm = .rw) (hsz : eblk.size = 4)
    (he : ExactErrno eBlk eblk h) :
    ErrnoSlot eBlk eblk h := ⟨eblk, he, ErrnoStateBlk.refl hk hp hsz⟩

theorem st_replace_atom_imp {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {P Q : HProp}
    (hS : St m atoms F) (hi : nth? atoms i = some P) (himp : ∀ h, P h → Q h) :
    St m (replaceAt atoms i Q) F := by
  obtain ⟨h1, h2, hP, hrest, hd, hH⟩ := hS.focus hi
  exact St.of_replace hi (himp h1 hP) hrest hd hH

theorem st_open_errnoSlot {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {eBlk : BlockId} {eblk0 : Block}
    (hS : St m atoms F) (hi : nth? atoms i = some (ErrnoSlot eBlk eblk0)) :
    ∃ eblk, ErrnoStateBlk eblk0 eblk ∧
      St m (replaceAt atoms i (ExactErrno eBlk eblk)) F := by
  obtain ⟨h1, h2, ⟨eblk, rfl, hst⟩, hrest, hd, hH⟩ := hS.focus hi
  exact ⟨eblk, hst, St.of_replace hi rfl hrest hd hH⟩

/-- Context validity under ANY `blk` satisfying `ErrnoStateBlk eblk0 blk` lent into `F`. -/
def QueryCtxInvErrno (tags : TypeEnv) (bBuiltin eBlk : BlockId) (eblk0 : Block)
    (pb : BlockId) (po : Int64) (F : PMem) : Prop :=
  ∀ blk, ErrnoStateBlk eblk0 blk →
    QueryCtxOk tags bBuiltin pb po (PMem.union (PMem.single eBlk blk) F)

theorem QueryCtxInvErrno.mono {tags : TypeEnv} {bBuiltin eBlk : BlockId} {eblk0 : Block}
    {pb : BlockId} {po : Int64} {F F' : PMem}
    (h : QueryCtxInvErrno tags bBuiltin eBlk eblk0 pb po F) (hsub : PMem.Sub F F') :
    QueryCtxInvErrno tags bBuiltin eBlk eblk0 pb po F' := by
  intro blk hst
  refine (queryCtxInv tags bBuiltin).mono (h blk hst) (fun x bx hx => ?_)
  rcases PMem.union_some.mp hx with h1 | ⟨h1n, h2⟩
  · exact PMem.union_some.mpr (.inl h1)
  · exact PMem.union_some.mpr (.inr ⟨h1n, hsub x bx h2⟩)

theorem QueryCtxInvErrno.of_lent_exact {tags : TypeEnv} {bBuiltin eBlk : BlockId}
    {eblk0 eblk : Block} {pb : BlockId} {po : Int64} {atoms : List HProp} {i : Nat}
    {hLent F : PMem}
    (h : QueryCtxInvErrno tags bBuiltin eBlk eblk0 pb po F)
    (hst : ErrnoStateBlk eblk0 eblk)
    (hl : sepList atoms hLent) (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hsub : PMem.Sub F (PMem.union hLent F)) :
    QueryCtxOk tags bBuiltin pb po (PMem.union hLent F) := by
  obtain ⟨h1, h2, _, rfl, he1, _⟩ := (sepList_nth hi).mp hl
  have he1' : h1 = PMem.single eBlk eblk := he1
  subst he1'
  have heIn : (PMem.union (PMem.single eBlk eblk) h2) eBlk = some eblk :=
    PMem.union_some.mpr (.inl (PMem.single_self _ _))
  refine (queryCtxInv tags bBuiltin).mono (h eblk hst) (fun x bx hx => ?_)
  rcases PMem.union_some.mp hx with h1' | ⟨_, h2'⟩
  · by_cases hxE : x = eBlk
    · subst hxE; rw [PMem.single_self] at h1'; cases h1'
      exact PMem.union_some.mpr (.inl heIn)
    · simp [PMem.single, hxE] at h1'
  · exact hsub x bx h2'

theorem QueryCtxInvErrno.of_lent_slot {tags : TypeEnv} {bBuiltin eBlk : BlockId}
    {eblk0 eblk1 : Block} {pb : BlockId} {po : Int64} {atoms : List HProp} {i : Nat}
    {hLent F : PMem}
    (h : QueryCtxInvErrno tags bBuiltin eBlk eblk0 pb po F)
    (hst01 : ErrnoStateBlk eblk0 eblk1)
    (hl : sepList atoms hLent) (hi : nth? atoms i = some (ErrnoSlot eBlk eblk1))
    (hsub : PMem.Sub F (PMem.union hLent F)) :
    QueryCtxOk tags bBuiltin pb po (PMem.union hLent F) := by
  obtain ⟨h1, h2, _, rfl, ⟨eblk2, he1, hst12⟩, _⟩ := (sepList_nth hi).mp hl
  subst he1
  have heIn : (PMem.union (PMem.single eBlk eblk2) h2) eBlk = some eblk2 :=
    PMem.union_some.mpr (.inl (PMem.single_self _ _))
  refine (queryCtxInv tags bBuiltin).mono (h eblk2 (hst01.trans hst12)) (fun x bx hx => ?_)
  rcases PMem.union_some.mp hx with h1' | ⟨_, h2'⟩
  · by_cases hxE : x = eBlk
    · subst hxE; rw [PMem.single_self] at h1'; cases h1'
      exact PMem.union_some.mpr (.inl heIn)
    · simp [PMem.single, hxE] at h1'
  · exact hsub x bx h2'

/-- A C string at `(b, o)` of length `sn` living either in frame `F` (`b ≠ eBlk`) or in
`ExactErrno eBlk eblk` (`b = eBlk`). -/
structure QueryStr (eBlk : BlockId) (eblk : Block) (F : PMem) (b : BlockId) (o : Int) (sn : Nat) : Prop where
  nonneg : 0 ≤ o
  cases : (b ≠ eBlk ∧ FStr F b o sn) ∨ (b = eBlk ∧ StrBlk eblk o.toNat sn)

theorem QueryStr.mono {eBlk : BlockId} {eblk : Block} {F F' : PMem} {b : BlockId} {o : Int} {sn : Nat}
    (h : QueryStr eBlk eblk F b o sn) (hsub : PMem.Sub F F') :
    QueryStr eBlk eblk F' b o sn :=
  ⟨h.nonneg, h.cases.imp (fun ⟨hne, hf⟩ => ⟨hne, hf.mono hsub⟩) id⟩

theorem QueryStr.tail {eBlk : BlockId} {eblk : Block} {F : PMem} {b : BlockId}
    {o o' : Int} {sn n' : Nat}
    (h : QueryStr eBlk eblk F b o sn) (h1 : o ≤ o') (h2 : o' + n' = o + sn) :
    QueryStr eBlk eblk F b o' n' := by
  have ho := h.nonneg
  refine ⟨by omega, ?_⟩
  rcases h.cases with ⟨hne, hf⟩ | ⟨rfl, hs⟩
  · exact .inl ⟨hne, hf.tail h1 h2⟩
  · refine .inr ⟨rfl, by have := hs.1; omega, fun j hj => ?_, ?_⟩
    · have hidx : o'.toNat + j = o.toNat + ((o' - o).toNat + j) := by omega
      rw [hidx]; exact hs.2.1 ((o' - o).toNat + j) (by omega)
    · have hidx : o'.toNat + n' = o.toNat + sn := by omega
      rw [hidx]; exact hs.2.2

theorem QueryStr.bound {eBlk : BlockId} {eblk : Block} {F : PMem} {b : BlockId} {o : Int} {sn : Nat}
    (h : QueryStr eBlk eblk F b o sn) : o + sn + 1 < 9223372036854775808 := by
  have ho := h.nonneg
  rcases h.cases with ⟨_, _, blk, _, hs⟩ | ⟨_, hs⟩
  · have h1 := hs.1
    have h2 := blk.sizeLt
    rw [ptrDiffLimit_val] at h2
    omega
  · have h1 := hs.1
    have h2 := eblk.sizeLt
    rw [ptrDiffLimit_val] at h2
    omega

theorem QueryStr.lent_fstr {eBlk : BlockId} {eblk : Block} {atoms : List HProp} {i : Nat}
    {hLent F : PMem} {b : BlockId} {o : Int} {sn : Nat}
    (h : QueryStr eBlk eblk F b o sn)
    (hl : sepList atoms hLent) (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hsub : PMem.Sub F (PMem.union hLent F)) :
    FStr (PMem.union hLent F) b o sn := by
  rcases h.cases with ⟨_, hf⟩ | ⟨hbEq, hs⟩
  · exact hf.mono hsub
  · subst b
    obtain ⟨h1, _, _, rfl, he1, _⟩ := (sepList_nth hi).mp hl
    have he1' : h1 = PMem.single eBlk eblk := he1
    subst he1'
    exact ⟨h.nonneg, eblk,
      PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _)))), hs⟩

theorem QueryStr.lent_fslice {eBlk : BlockId} {eblk : Block} {atoms : List HProp} {i : Nat}
    {hLent F : PMem} {b : BlockId} {o : Int} {sn : Nat}
    (h : QueryStr eBlk eblk F b o sn)
    (hl : sepList atoms hLent) (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hsub : PMem.Sub F (PMem.union hLent F)) :
    FSlice (PMem.union hLent F) b o (o.toNat + sn + 1) :=
  FSlice.of_fstr (h.lent_fstr hl hi hsub)

theorem QueryStr.block {eBlk : BlockId} {eblk : Block} {m : Mem} {atoms : List HProp} {i : Nat}
    {F : PMem} {b : BlockId} {o : Int} {sn : Nat}
    (h : QueryStr eBlk eblk F b o sn) (hS : St m atoms F)
    (hi : nth? atoms i = some (ExactErrno eBlk eblk)) :
    ∃ blk, m.blocks b = some blk ∧ StrBlk blk o.toNat sn := by
  rcases h.cases with ⟨_, _, blk, hF, hs⟩ | ⟨rfl, hs⟩
  · exact ⟨blk, hS.frame_block hF, hs⟩
  · obtain ⟨_, _, rfl, _, _, hH⟩ := hS.focus hi
    exact ⟨eblk, hH.block (PMem.union_some.mpr (.inl (PMem.single_self _ _))), hs⟩

private theorem modsOwned_of_modsAt {atoms : List HProp} {i : Nat} :
    ∀ {mods : ModSet}, ModsAt atoms i mods → ModsOwned atoms mods
  | [], _ => trivial
  | _ :: _, ⟨⟨j, B, _, hj, hB⟩, hrest⟩ => ⟨⟨j, B, hj, hB⟩, modsOwned_of_modsAt hrest⟩

theorem QueryStr.no_conflict {eBlk : BlockId} {eblk : Block} {m : Mem} {atoms : List HProp}
    {i : Nat} {F : PMem} {mods : ModSet} {b : BlockId} {o : Int} {sn : Nat}
    (h : QueryStr eBlk eblk F b o sn) (hS : St m atoms F)
    (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hm : ModsAt atoms i mods) (off : Int64) (n : Nat) :
    mods.conflicts b off n = false := by
  rcases h.cases with ⟨_, _, blk, hF, _⟩ | ⟨rfl, _⟩
  · exact hS.no_conflict_frame hF (modsOwned_of_modsAt hm) off n
  · exact hS.no_conflict hi isBlock_exactErrno hm off n

theorem QueryStr.read {tags : TypeEnv} {eBlk : BlockId} {eblk : Block} {m : Mem}
    {atoms : List HProp} {i : Nat} {F : PMem} {el : CTy} {k : IntKind}
    {b : BlockId} {o q : Int} {sn : Nat}
    (h : QueryStr eBlk eblk F b o sn) (hS : St m atoms F)
    (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hel : ByteTy el k) (h0 : o ≤ q) (h1 : q ≤ o + sn) :
    ∃ x : BitVec k.bits, readVal tags m b (Int64.ofInt q) el = some (.int k x) ∧
      (x.toNat = 0 ↔ q = o + sn) := by
  have ho := h.nonneg
  obtain ⟨blk, hb, hs⟩ := h.block hS hi
  have hs1 := hs.1
  obtain ⟨u, hu, hu0⟩ := hs.byte_at (q := q.toNat) (by omega) (by omega)
  obtain ⟨x, hrd, hx⟩ := C99.Logic.readVal_byte (tags := tags) hb hel (by omega) (by omega) hu
  exact ⟨x, hrd, by rw [hx, hu0]; omega⟩

/-! ### `SafeN` Stepping Rules for `QueryStr` (Uniform for `b ≠ eBlk` and `b = eBlk`) -/

section QStrRules
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

theorem SafeN.qstr_deref {n : Nat} {pty el : CTy} {eBlk b : BlockId} {eblk : Block} {sn : Nat}
    {k : IntKind} {o q : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hstr : QueryStr eBlk eblk F b o sn)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hmods : mods.conflicts b (Int64.ofInt q) (sizeofTy prog.tags el) = false)
    (h0 : o ≤ q) (h1 : q ≤ o + sn)
    (hk : ∀ x : BitVec k.bits, (x.toNat = 0 ↔ q = o + sn) → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt q)) pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨x, hrd, hx⟩ := hstr.read (tags := prog.tags) hS hi hel h0 h1
  refine SafeN.of_exprPure ?_ (hk x hx)
  unfold stepExprPure
  simp [hpty, readPlace_scalar hel.1 hmods hrd]

theorem SafeN.qstr_index {n : Nat} {ity pty el : CTy} {eBlk b : BlockId} {eblk : Block} {sn : Nat}
    {kk k : IntKind} {bv : BitVec kk.bits} {o p idx : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hstr : QueryStr eBlk eblk F b o sn)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (hmods : mods.conflicts b (Int64.ofInt (p + idx)) (sizeofTy prog.tags el) = false)
    (hp0 : 0 ≤ p) (hp1 : p ≤ o + sn + 1) (h0 : o ≤ p + idx) (h1 : p + idx ≤ o + sn)
    (hk : ∀ x : BitVec k.bits, (x.toNat = 0 ↔ p + idx = o + sn) → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b (Int64.ofInt p)) pty :: fs))
        ctx mods) env blks m os kc) := by
  have ho := hstr.nonneg
  obtain ⟨blk, hb, hs⟩ := hstr.block hS hi
  obtain ⟨x, hrd, hx⟩ := hstr.read (tags := prog.tags) hS hi hel h0 h1
  have hlen : o.toNat + sn + 1 ≤ blk.size := by have := hs.1; omega
  have hadd := evalPtrAdd_bytes (cfg := cfg) (tags := prog.tags) (el := el) (o := p) (idx := idx) hb
    (hel.sizeof _) hlen hp0 (by omega) (by omega) (by omega)
  refine SafeN.of_exprPure ?_ (hk x hx)
  unfold stepExprPure
  simp only [hpty, hidx.valAsInt, hadd, readPlace_scalar hel.1 hmods hrd, bind, Option.bind]
  rfl

theorem SafeN.qstr_bptr_inc_dec {n : Nat} {b eBlk bb : BlockId} {eblk : Block}
    {ty lty el : CTy} {kd : AllocKind} {op : IncDecOp} {res : Val}
    {o q d : Int} {sn : Nat} {ke : IntKind}
    {i j : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt q)))))
    (hj : nth? atoms j = some (ExactErrno eBlk eblk))
    (hstr : QueryStr eBlk eblk F bb o sn)
    (hlty : lty.unqual = ty.unqual) (hpty : lty.unqual = .ptr el) (hel : ByteTy el ke)
    (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hd : d = incDecDelta op)
    (hres : (incDecIsPre op = true ∧ res = .ptr bb (Int64.ofInt (q + d))) ∨
      (incDecIsPre op = false ∧ res = .ptr bb (Int64.ofInt q)))
    (h0 : 0 ≤ q) (h1 : q ≤ o + sn + 1) (h2 : 0 ≤ q + d) (h3 : q + d ≤ o + sn + 1)
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt (q + d)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os kc) := by
  have ho := hstr.nonneg
  obtain ⟨blk, hb, hs⟩ := hstr.block hS hj
  have hlen : o.toNat + sn + 1 ≤ blk.size := by have := hs.1; omega
  have hsk : scalarKind? ty = some .ptr := by unfold scalarKind?; rw [← hlty, hpty]
  have hidx : valAsInt? (.int .i32 (BitVec.ofInt 32 (incDecDelta op))) = some (.i32, d) := by
    subst hd; cases op <;> rfl
  have hop := applyBinary_bptr_add (cfg := cfg) (tags := prog.tags) (ity := .int .i32) hb hpty
    (hel.sizeof _) hidx hlen h0 (by omega) h2 (by omega)
  exact SafeN.inc_dec hS hi hlty hsk hnc hmods hop trivial hres hk

theorem SafeN.qstr_bptr_add {n : Nat} {ity pty el : CTy} {eBlk b : BlockId} {eblk : Block}
    {o p idx : Int} {sn : Nat} {kk k : IntKind} {bv : BitVec kk.bits}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hstr : QueryStr eBlk eblk F b o sn)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k) (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ p) (h1 : p ≤ o + sn + 1) (h2 : 0 ≤ p + idx) (h3 : p + idx ≤ o + sn + 1)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (p + idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .add (.ptr b (Int64.ofInt p)) pty :: fs))
        ctx mods) env blks m os kc) := by
  have ho := hstr.nonneg
  obtain ⟨blk, hb, hs⟩ := hstr.block hS hi
  have hlen : o.toNat + sn + 1 ≤ blk.size := by have := hs.1; omega
  exact SafeN.binop
    (applyBinary_bptr_add hb hpty (hel.sizeof _) hidx.valAsInt hlen h0 (by omega) h2 (by omega)) hk

theorem SafeN.qstr_bptr_sub {n : Nat} {ity pty el : CTy} {eBlk b : BlockId} {eblk : Block}
    {o p idx : Int} {sn : Nat} {kk k : IntKind} {bv : BitVec kk.bits} {pv : Val}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hp : pv = .ptr b (Int64.ofInt p))
    (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hstr : QueryStr eBlk eblk F b o sn)
    (hpty : pty.unqual = .ptr el) (hity : ity.isPtr = false) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ p) (h1 : p ≤ o + sn + 1) (h2 : 0 ≤ p - idx) (h3 : p - idx ≤ o + sn + 1)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (p - idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .sub pv pty :: fs))
        ctx mods) env blks m os kc) := by
  subst hp
  have ho := hstr.nonneg
  obtain ⟨blk, hb, hs⟩ := hstr.block hS hi
  have hlen : o.toNat + sn + 1 ≤ blk.size := by have := hs.1; omega
  exact SafeN.binop
    (applyBinary_bptr_sub hb hpty hity (hel.sizeof _) hidx.valAsInt hlen h0 (by omega) h2 (by omega)) hk

theorem SafeN.qstr_bptr_cmp {n : Nat} {t1 t2 : CTy} {op : BinOp} {eBlk b : BlockId} {eblk : Block}
    {o o1 o2 : Int} {sn : Nat} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (ExactErrno eBlk eblk))
    (hstr : QueryStr eBlk eblk F b o sn)
    (ht1 : t1.isPtr = true) (hop : isCmpOp op = true)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ o + sn + 1) (h2 : 0 ≤ o2) (h2' : o2 ≤ o + sn + 1)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if cmpOrd op o1 o2 then 1 else 0)) (.int .i32)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt o2)) t2)
        (.binRhsF op (.ptr b (Int64.ofInt o1)) t1 :: fs)) ctx mods) env blks m os kc) := by
  have ho := hstr.nonneg
  obtain ⟨blk, hb, hs⟩ := hstr.block hS hi
  have hlen : o.toNat + sn + 1 ≤ blk.size := by have := hs.1; omega
  exact SafeN.binop (applyBinary_bptr_cmp hb ht1 hop hlen h1 (by omega) h2 (by omega)) hk

end QStrRules

set_option hygiene false in
local macro "c_nomods_qstr" : tactic => `(tactic| first
  | rfl
  | (refine QueryStr.no_conflict (by assumption) hS (by c_nth) ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_at))))

set_option hygiene false in
local macro_rules
  | `(tactic| c_step_ext) => `(tactic| first
    | (c_top_frame incDecF;
       apply SafeN.qstr_bptr_inc_dec (hS := hS); c_nth; c_nth; assumption;
       rfl; rfl; exact ⟨rfl, rfl⟩; rfl; c_nomods;
       (first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _));
       (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
       c_side; c_side; c_side; c_side; clear hS; intro _ hS)
    | (c_top_frame derefF;
       apply SafeN.qstr_deref (hS := hS); c_nth; assumption; rfl; exact ⟨rfl, rfl⟩;
       c_nomods_qstr; c_side; c_side;
       intro (x : BitVec 8) (hx0 : x.toNat = 0 ↔ _);
       have hxb : x.toNat < 256 := x.isLt;
       have hxz : x.toInt = 0 ↔ x.toNat = 0 := toInt_eq_zero_iff8 x)
    | (c_top_frame indexIdxF;
       apply SafeN.qstr_index (hS := hS); c_nth; assumption; rfl; exact ⟨rfl, rfl⟩;
       (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); c_nomods_qstr;
       c_side; c_side; c_side; c_side;
       intro (x : BitVec 8) (hx0 : x.toNat = 0 ↔ _);
       (try simp (disch := omega) only [IntKind.bits, ofInt32_toInt_of_range] at hx0);
       have hxb : x.toNat < 256 := x.isLt;
       have hxz : x.toInt = 0 ↔ x.toNat = 0 := toInt_eq_zero_iff8 x)
    | (c_top_frame binRhsF; first
       | (apply SafeN.qstr_bptr_add (hS := hS); c_nth; assumption; rfl; exact ⟨rfl, rfl⟩;
          (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
          c_side; c_side; c_side; c_side)
       | (apply SafeN.qstr_bptr_sub (hS := hS); c_ptr_shape; c_nth; assumption; rfl; rfl;
          exact ⟨rfl, rfl⟩; c_intof; c_side; c_side; c_side; c_side)
       | (apply SafeN.qstr_bptr_cmp (hS := hS); c_nth; assumption; rfl; rfl;
          c_side; c_side; c_side; c_side)))

/-! ## 2. Specs for the 8 `malloc`-Chain Functions with Owned `ErrnoSlot` / `ExactErrno` -/

structure StrdupErrnoG where
  b : BlockId
  o : Int
  n : Nat
  eblkSnap : Block

/-- `psl_strdup(s)`: `s` is a stack/frame `PslCStr`; `ErrnoSlot eBlk g.eblkSnap` is owned in `h`. -/
def strdupErrnoSpec (eBlk : BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [strP]
  retTy := .ptr (.int .i8)
  ghost := StrdupErrnoG
  pre := fun g args h => args = [.ptr g.b (Int64.ofInt g.o)] ∧ sepList [ErrnoSlot eBlk g.eblkSnap] h
  ro := fun g _ F => PslCStr tags F g.b (.int .i8) g.o g.n
  post := fun g _ rv h =>
    (rv = .null ∧ sepList [ErrnoSlot eBlk g.eblkSnap] h) ∨
    ∃ (b : BlockId) (cap : Nat) (vals : Nat → Option Val) (n : Nat),
      (rv = .ptr b 0 ∧ n < cap ∧ IsStr vals n) ∧
      sepList [ErrnoSlot eBlk g.eblkSnap, arr tags .heap b (.int .i8) cap vals] h

structure ToAsciiErrnoG where
  b : BlockId
  o : Int
  n : Nat
  sb : BlockId
  skd : AllocKind
  sv : Option Val
  eblkCur : Block

/-- `psl_idna_toASCII(idna, utf8, &ascii)`: consumes `[slot ascii, ExactErrno eBlk eblkCur]`,
returns `[slot ascii, ErrnoSlot eBlk eblkCur]` (plus optional heap `arr`). -/
def idnaToASCIIErrnoSpec (eBlk : BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [idnaP, strP, .ptr (.ptr (.int .i8))]
  retTy := .int .i32
  ghost := ToAsciiErrnoG
  pre := fun g args h =>
    (∃ iv, args = [iv, .ptr g.b (Int64.ofInt g.o), .ptr g.sb 0]) ∧
    g.skd ≠ .global ∧
    g.eblkCur.kind = .global ∧ g.eblkCur.perm = .rw ∧ g.eblkCur.size = 4 ∧
    sepList [slot tags g.skd g.sb (.ptr (.int .i8)) g.sv, ExactErrno eBlk g.eblkCur] h
  ro := fun g _ F => QueryStr eBlk g.eblkCur F g.b g.o g.n
  post := fun g _ rv h => ∃ r : BitVec 32, rv = .int .i32 r ∧
    ((r = 0 ∧ ∃ (b : BlockId) (cap : Nat) (vals : Nat → Option Val) (n : Nat),
        n < cap ∧ IsStr vals n ∧
        sepList [slot tags g.skd g.sb (.ptr (.int .i8)) (some (.ptr b 0)),
                 ErrnoSlot eBlk g.eblkCur,
                 arr tags .heap b (.int .i8) cap vals] h) ∨
     (r ≠ 0 ∧ ∃ sv',
        sepList [slot tags g.skd g.sb (.ptr (.int .i8)) sv', ErrnoSlot eBlk g.eblkCur] h))

structure IpsErrnoG where
  pb : BlockId
  po : Int64
  b : BlockId
  o : Int
  n : Nat
  eblkCur : Block

/-- `is_public_suffix(psl, domain, type)` owning `ExactErrno eBlk g.eblkCur` on entry and
returning `ErrnoSlot eBlk g.eblkCur`. -/
def isPublicSuffixErrnoSpec (bBuiltin eBlk : BlockId) (eblk0 : Block) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP, .int .i32]
  retTy := .int .i32
  ghost := IpsErrnoG
  pre := fun g args h =>
    (∃ ty : BitVec 32, args = [.ptr g.pb g.po, .ptr g.b (Int64.ofInt g.o), .int .i32 ty]) ∧
    ErrnoStateBlk eblk0 g.eblkCur ∧
    sepList [ExactErrno eBlk g.eblkCur] h
  ro := fun g _ F =>
    QueryCtxInvErrno tags bBuiltin eBlk eblk0 g.pb g.po F ∧
    QueryStr eBlk g.eblkCur F g.b g.o g.n
  post := fun g _ rv h =>
    (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [ErrnoSlot eBlk g.eblkCur] h

/-- `psl_is_public_suffix(psl, domain)` owning `ExactErrno eBlk eblk0`. -/
def publicSuffixErrnoSpec (bBuiltin eBlk : BlockId) (eblk0 : Block) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP]
  retTy := .int .i32
  ghost := PslG
  pre := fun g args h =>
    (∃ pv dv, args = [pv, dv] ∧
      (pv = .null ∨ pv = .ptr g.pb g.po) ∧
      (dv = .null ∨ dv = .ptr g.b (Int64.ofInt g.o))) ∧
    eblk0.kind = .global ∧ eblk0.perm = .rw ∧ eblk0.size = 4 ∧
    sepList [ExactErrno eBlk eblk0] h
  ro := fun g args F => args.head? ≠ some .null → args[1]? ≠ some .null →
    QueryCtxInvErrno tags bBuiltin eBlk eblk0 g.pb g.po F ∧
    QueryStr eBlk eblk0 F g.b g.o g.n
  post := fun _ _ rv h =>
    (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [ErrnoSlot eBlk eblk0] h

/-- `psl_is_public_suffix2(psl, domain, type)` owning `ExactErrno eBlk eblk0`. -/
def publicSuffix2ErrnoSpec (bBuiltin eBlk : BlockId) (eblk0 : Block) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP, .int .i32]
  retTy := .int .i32
  ghost := PslG
  pre := fun g args h =>
    (∃ (pv : Val) (dv : Val) (ty : BitVec 32), args = [pv, dv, .int .i32 ty] ∧
      (pv = .null ∨ pv = .ptr g.pb g.po) ∧
      (dv = .null ∨ dv = .ptr g.b (Int64.ofInt g.o))) ∧
    eblk0.kind = .global ∧ eblk0.perm = .rw ∧ eblk0.size = 4 ∧
    sepList [ExactErrno eBlk eblk0] h
  ro := fun g args F => args.head? ≠ some .null → args[1]? ≠ some .null →
    QueryCtxInvErrno tags bBuiltin eBlk eblk0 g.pb g.po F ∧
    QueryStr eBlk eblk0 F g.b g.o g.n
  post := fun _ _ rv h =>
    (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [ErrnoSlot eBlk eblk0] h

/-- Post-state domain pointer validity returned by `psl_unregistrable_domain` and
`psl_registrable_domain` alongside `ErrnoSlot eBlk eblk0`. -/
def DomainRetErrno (eBlk : BlockId) (eblk0 : Block) (b : BlockId) (o : Int) (sn : Nat)
    (rv : Val) (h : PMem) : Prop :=
  ∃ blk, h = PMem.single eBlk blk ∧ ErrnoStateBlk eblk0 blk ∧
    (rv = .null ∨
     ∃ j : Nat, rv = .ptr b (Int64.ofInt (o + j)) ∧
       (b ≠ eBlk → j ≤ sn) ∧
       (b = eBlk → ErrnoStrValid eblk0 o sn blk (o + j)))

/-- `psl_unregistrable_domain` / `psl_registrable_domain` owning `ExactErrno eBlk eblk0`. -/
def domainErrnoSpec (bBuiltin eBlk : BlockId) (eblk0 : Block) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP]
  retTy := strP
  ghost := PslG
  pre := fun g args h =>
    (∃ pv dv, args = [pv, dv] ∧
      (pv = .null ∨ pv = .ptr g.pb g.po) ∧
      (dv = .null ∨ dv = .ptr g.b (Int64.ofInt g.o))) ∧
    eblk0.kind = .global ∧ eblk0.perm = .rw ∧ eblk0.size = 4 ∧
    sepList [ExactErrno eBlk eblk0] h
  ro := fun g args F => args.head? ≠ some .null → args[1]? ≠ some .null →
    QueryCtxInvErrno tags bBuiltin eBlk eblk0 g.pb g.po F ∧
    QueryStr eBlk eblk0 F g.b g.o g.n
  post := fun g _ rv h => DomainRetErrno eBlk eblk0 g.b g.o g.n rv h

/-- `psl_is_cookie_domain_acceptable` owning `ExactErrno eBlk eblk0`. -/
def cookieErrnoSpec (bBuiltin eBlk : BlockId) (eblk0 : Block) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP, strP]
  retTy := .int .i32
  ghost := CookieG
  pre := fun g args h =>
    (∃ pv hv cv, args = [pv, hv, cv] ∧
      (pv = .null ∨ pv = .ptr g.pb g.po) ∧
      (hv = .null ∨ hv = .ptr g.bh (Int64.ofInt g.oh)) ∧
      (cv = .null ∨ cv = .ptr g.bc (Int64.ofInt g.oc))) ∧
    eblk0.kind = .global ∧ eblk0.perm = .rw ∧ eblk0.size = 4 ∧
    sepList [ExactErrno eBlk eblk0] h
  ro := fun g args F => args.head? ≠ some .null → args[1]? ≠ some .null → args[2]? ≠ some .null →
    QueryCtxInvErrno tags bBuiltin eBlk eblk0 g.pb g.po F ∧
    QueryStr eBlk eblk0 F g.bh g.oh g.nh ∧
    QueryStr eBlk eblk0 F g.bc g.oc g.nc
  post := fun _ _ rv h =>
    (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [ErrnoSlot eBlk eblk0] h

/-- Spec table combining the 40 pure callees (from `Γ`) with our 8 `ErrnoSlot` specs. -/
def ΓErrno (bBuiltin eBlk : BlockId) (eblk0 : Block) (tags : TypeEnv) : SpecTable :=
  fun f =>
    match f with
    | "malloc" => some (mallocErrnoSlotSpec eBlk)
    | "psl_strdup" => some (strdupErrnoSpec eBlk tags)
    | "psl_idna_toASCII" => some (idnaToASCIIErrnoSpec eBlk tags)
    | "is_public_suffix" => some (isPublicSuffixErrnoSpec bBuiltin eBlk eblk0 tags)
    | "psl_is_public_suffix" => some (publicSuffixErrnoSpec bBuiltin eBlk eblk0 tags)
    | "psl_is_public_suffix2" => some (publicSuffix2ErrnoSpec bBuiltin eBlk eblk0 tags)
    | "psl_unregistrable_domain" => some (domainErrnoSpec bBuiltin eBlk eblk0 tags)
    | "psl_registrable_domain" => some (domainErrnoSpec bBuiltin eBlk eblk0 tags)
    | "psl_is_cookie_domain_acceptable" => some (cookieErrnoSpec bBuiltin eBlk eblk0 tags)
    | _ => Libpsl.PslSafety.Γ (queryCtxInv tags bBuiltin) (some eBlk) tags f

/-! ## 3. Bodies: `psl_strdup`, `psl_idna_toASCII`, `is_public_suffix`, `psl_is_public_suffix{,2}` -/

section Bodies
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {bBuiltin eBlk : BlockId} {eblk0 : Block}

set_option maxHeartbeats 1500000 in
theorem psl_strdup_errno_body (hL : Libpsl.PslSafety.Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (ΓErrno bBuiltin eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_strdup" pslTU_fn_psl_strdup
      (strdupErrnoSpec eBlk prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_malloc
  have hp3 := hL.proto_strcpy
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "malloc" (by simp [callees])
  have he3 := hL.no_enum "strcpy" (by simp [callees])
  have hu1 := hL.unbound "psl_strdup" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "psl_strdup" "malloc" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "psl_strdup" "strcpy" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨b, o, sn, eblkSnap⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  have hstr : PslCStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  have hbound := hstr.fstr.bound
  refine body_enter (atoms0 := [ErrnoSlot eBlk eblkSnap]) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_fn_name []
  c_steps
  c_call [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hstr.fstr.mono hs)
  c_open ⟨⟨r, rfl, hr⟩, hl⟩
  c_steps
  -- Atoms: 0:slot s, 1:ErrnoSlot eBlk eblkSnap
  c_call [1] eblkSnap (fun _ hl => ⟨⟨_, rfl⟩, hl⟩) (fun _ _ => trivial)
  obtain ⟨h1, hpost, hre⟩ := hS.head_elim
  rcases hpost with ⟨rfl, hlE⟩ | ⟨hb, n', hargs, rfl, hlE⟩
  · replace hS := St.flat_head (hre _ hlE)
    clear hre hlE
    simp only [List.cons_append, List.nil_append] at hS
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
  · replace hS := St.flat_head (hre _ hlE)
    clear hre hlE
    simp only [List.cons_append, List.nil_append] at hS
    replace hS := st_replace_atom_imp (Q := arr prog.tags .heap hb (.int .i8) n'.toNat (fun _ => none))
      hS (i := 1) rfl
      (fun _ hh => heapBlock_arr_bytes (tags := prog.tags) (el := .int .i8) (k := .i8) ⟨rfl, rfl⟩ (Nat.le_refl _) hh)
    dsimp only [replaceAt] at hS
    have hn' : n'.toNat = sn + 1 := by
      dsimp only [IntKind.signed, IntKind.bits, ofIntCast] at hargs
      simp only [Bool.false_eq_true, ↓reduceIte, u64_arg', List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons.injEq, and_true] at hargs
      have h1' : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
      cases hargs
      rw [h1']
      show (BitVec.ofInt 64 ((r.toNat : Int) + 1)).toNat = sn + 1
      rw [BitVec.toNat_ofInt]
      simp only [Nat.reducePow]
      omega
    clear hargs
    generalize n'.toNat = cap at hS hn'
    subst hn'
    c_steps
    c_fn_name []
    c_steps
    c_call [2] (⟨hb, .heap, sn + 1, fun _ => none, b, o, sn⟩ : Libpsl.PslSafety.StrcpyG)
      (fun _ hl => ⟨⟨rfl, Nat.lt_succ_self sn⟩, hl⟩) (fun _ hs => hstr.fstr.mono hs)
    c_open ⟨vals', ⟨rfl, hstr', _⟩, hl⟩
    c_steps
    c_exit (fun _ hl => .inr ⟨_, _, _, _, ⟨rfl, Nat.lt_succ_self sn, hstr'⟩,
      by
        obtain ⟨h1, h2, hd, rfl, hA, hB⟩ := hl
        exact ⟨h2, h1, hd.symm, PMem.union_comm hd, sep_emp_right.mp hB, sep_emp_right.mpr hA⟩⟩)

set_option maxHeartbeats 2500000 in
theorem psl_idna_toASCII_errno_body (hL : Libpsl.PslSafety.Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (ΓErrno bBuiltin eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_idna_toASCII" pslTU_fn_psl_idna_toASCII
      (idnaToASCIIErrnoSpec eBlk prog.tags) := by
  have hp1 := hL.proto_domain_to_punycode
  have hp2 := hL.proto_psl_strdup
  have he1 := hL.no_enum "domain_to_punycode" (by simp [callees])
  have he2 := hL.no_enum "psl_strdup" (by simp [callees])
  have hu1 := hL.unbound "psl_idna_toASCII" "domain_to_punycode" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "psl_idna_toASCII" "psl_strdup" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨b, o, sn, sb, skd, sv, eblkCur⟩ := g
  obtain ⟨⟨iv, rfl⟩, hskd, hek, hep, hesz, hl⟩ := hpre
  have hstr : QueryStr eBlk eblkCur F b o sn := hro
  refine body_enter (atoms0 := [slot prog.tags skd sb (.ptr (.int .i8)) sv, ExactErrno eBlk eblkCur])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  have hsz : sizeofTy prog.tags ((CTy.int IntKind.i8).array (some 128)) = 128 := by
    rw [sizeofTy_array, ByteTy.sizeof prog.tags ⟨rfl, rfl⟩]
  simp only [hsz]
  -- Atoms: 0:arr ascii_buf, 1:slot ret, 2:slot ascii, 3:slot utf8, 4:slot idna, 5:slot sb, 6:ExactErrno
  -- Lend ExactErrno (idx 5 after picking 0) into F for `domain_to_punycode`!
  c_call_lend [0] (⟨b, o, sn, _, .stack, 128, fun _ => none⟩ : PunyG)
    (fun _ hl => ⟨⟨_, rfl, by dsimp only [IntKind.signed, IntKind.bits]; decide, by
      have hb := hstr.bound
      have ho := hstr.nonneg
      show 128 + sn + 5 < 18446744073709551616
      omega⟩, hl⟩)
    (fun _ hl2 hs => ⟨hstr.lent_fstr hl2 (i := 5) rfl hs⟩)
  c_open ⟨r, vals', ⟨rfl, hok⟩, hl⟩
  c_steps
  · -- converted: call `psl_strdup(ascii_buf)` passing `ErrnoSlot eBlk eblkCur` (idx 6) and lending `ascii_buf` (idx 0)
    obtain ⟨n', hn', hz, hnz⟩ := hok (BitVec.eq_of_toInt_eq (hc.trans (by decide)))
    replace hS := st_replace_atom_imp hS (i := 6) rfl
      (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
    dsimp only [replaceAt] at hS
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [6] (⟨_, 0, n', eblkCur⟩ : StrdupErrnoG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 _ => ⟨(arr_cstr hl2 (i := 0) rfl ⟨rfl, rfl⟩ hn' hz hnz
        (fun _ _ hb => PMem.union_some.mpr (.inl hb))).fstr⟩)
    obtain ⟨_, hpost, hre⟩ := hS.head_elim
    rcases hpost with ⟨rfl, hl⟩ | ⟨hb, cap, hvals, pn, ⟨rfl, hpn, hstrv⟩, hl⟩
    · replace hS := St.flat_head (hre _ hl)
      clear hre hl
      simp only [List.cons_append, List.nil_append] at hS
      c_steps
      replace hS : St _ [slot prog.tags skd sb (.ptr (.int .i8)) (some .null), ErrnoSlot eBlk eblkCur] F :=
        St.pick_all hS (by c_pick_all)
      c_exit (fun _ hl => ⟨_, rfl, .inr ⟨by decide, _, hl⟩⟩)
    · replace hS := St.flat_head (hre _ hl)
      clear hre hl
      simp only [List.cons_append, List.nil_append] at hS
      c_steps
      replace hS : St _ [slot prog.tags skd sb (.ptr (.int .i8)) (some (.ptr hb 0)),
          ErrnoSlot eBlk eblkCur, arr prog.tags .heap hb (.int .i8) cap hvals] F :=
        St.pick_all hS (by c_pick_all)
      c_exit (fun _ hl => ⟨_, rfl, .inl ⟨rfl, hb, cap, hvals, pn, hpn, hstrv, hl⟩⟩)
  · -- not converted: convert `ExactErrno` -> `ErrnoSlot` and exit
    replace hS := st_replace_atom_imp hS (i := 6) rfl
      (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
    dsimp only [replaceAt] at hS
    c_steps
    c_exit (fun _ hl => ⟨_, rfl, .inr ⟨by decide, _, hl⟩⟩)

set_option maxHeartbeats 4000000 in
theorem is_public_suffix_errno_body (hL : Libpsl.PslSafety.Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (ΓErrno bBuiltin eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "is_public_suffix" pslTU_fn_is_public_suffix
      (isPublicSuffixErrnoSpec bBuiltin eBlk eblk0 prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_memchr
  have hp3 := hL.proto_lookup_suffix
  have hp4 := hL.proto_str_is_ascii
  have hp5 := hL.proto_psl_idna_open
  have hp6 := hL.proto_psl_idna_toASCII
  have hp7 := hL.proto_free
  have hp8 := hL.proto_psl_idna_close
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "memchr" (by simp [callees])
  have he3 := hL.no_enum "lookup_suffix" (by simp [callees])
  have he4 := hL.no_enum "str_is_ascii" (by simp [callees])
  have he5 := hL.no_enum "psl_idna_open" (by simp [callees])
  have he6 := hL.no_enum "psl_idna_toASCII" (by simp [callees])
  have he7 := hL.no_enum "free" (by simp [callees])
  have he8 := hL.no_enum "psl_idna_close" (by simp [callees])
  have hu1 := hL.unbound "is_public_suffix" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "is_public_suffix" "memchr" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "is_public_suffix" "lookup_suffix" (by simp [callers]) (by simp [callees])
  have hu4 := hL.unbound "is_public_suffix" "str_is_ascii" (by simp [callers]) (by simp [callees])
  have hu5 := hL.unbound "is_public_suffix" "psl_idna_open" (by simp [callers]) (by simp [callees])
  have hu6 := hL.unbound "is_public_suffix" "psl_idna_toASCII" (by simp [callers]) (by simp [callees])
  have hu7 := hL.unbound "is_public_suffix" "free" (by simp [callers]) (by simp [callees])
  have hu8 := hL.unbound "is_public_suffix" "psl_idna_close" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨pb, po, b, o, sn, eblkCur⟩ := g
  obtain ⟨⟨ty, rfl⟩, hstCur, hl⟩ := hpre
  obtain ⟨hctx, hstr⟩ : QueryCtxInvErrno prog.tags bBuiltin eBlk eblk0 pb po F ∧
      QueryStr eBlk eblkCur F b o sn := hro
  have ho := hstr.nonneg
  have hbound := hstr.bound
  have hek := hstCur.1
  have hep := hstCur.2.1
  have hesz := hstCur.2.2.1
  refine body_enter (atoms0 := [ExactErrno eBlk eblkCur]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_to_if
  -- Atoms: 0:rc, 1:domain_len, 2:type, 3:domain, 4:psl, 5:ExactErrno
  c_join (fun (a : IpsD o sn) =>
    [_, _, _, slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _, ExactErrno eBlk eblkCur])
    ⟨o, by omega⟩
  · -- after the leading dot: `domain` is at `od`
    obtain ⟨od, hod0, hod1⟩ := a
    dsimp only at hS
    have htail : QueryStr eBlk eblkCur F b od (o + sn - od).toNat :=
      hstr.tail (by omega) (by omega)
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] (⟨b, od, (o + sn - od).toNat⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 hs => htail.lent_fstr hl2 (i := 5) rfl hs)
    c_open ⟨⟨r, rfl, hr⟩, hl⟩
    c_to_if
    rw [u64_arg'] at hS
    c_join (fun (a : IpsL (o + sn - od).toNat) =>
      [_, slot _ _ _ _ (some (.int .u64 a.dl)), _, _, _, ExactErrno eBlk eblkCur])
      ⟨r, by omega⟩
    · -- after the trailing dot: `domain_len` is at most the length
      obtain ⟨dl, hdl⟩ := a
      dsimp only at hS
      c_to_if
      c_join (fun (_ : Unit) => [_, _, _, _, _, ExactErrno eBlk eblkCur]) ()
      · -- the lookups
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨pb, po, b, od, od.toNat + (o + sn - od).toNat + 1⟩ : LsG)
          (fun _ hl => ⟨⟨_, _, rfl, by dsimp only; omega, by c_arg_norm; omega⟩, hl⟩)
          (fun _ hl2 hs => ⟨hctx.of_lent_exact hstCur hl2 (i := 5) rfl hs,
            htail.lent_fslice hl2 (i := 5) rfl hs⟩)
        c_open ⟨⟨r1, rfl⟩, hl⟩
        c_steps
        · -- found: `return 1`
          replace hS := st_replace_atom_imp hS (i := 0) rfl
            (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
          dsimp only [replaceAt] at hS
          c_steps
          c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨b, od, (o + sn - od).toNat⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hl2 hs => ⟨htail.lent_fstr hl2 (i := 5) rfl hs⟩)
        c_open ⟨⟨r2, rfl⟩, hl⟩
        c_steps
        · -- not ASCII: convert and look the conversion up
          c_steps
          c_fn_name []
          c_steps
          c_call0 () (fun _ hl => ⟨rfl, hl⟩)
          c_open ⟨rfl, hl⟩
          c_steps
          c_fn_name []
          c_steps
          -- Atoms: 0:punycode, 1:idna, 2:rc, 3:domain_len, 4:type, 5:domain, 6:psl, 7:ExactErrno
          c_call_lend [0, 7] (⟨b, od, (o + sn - od).toNat, _, .stack, none, eblkCur⟩ : ToAsciiErrnoG)
            (fun _ hl => ⟨⟨_, rfl⟩, by dsimp only; decide, hek, hep, hesz, hl⟩)
            (fun _ _ hs => htail.mono hs)
          obtain ⟨_, ⟨r3, rfl, hcase⟩, hre⟩ := hS.head_elim
          rcases hcase with ⟨rfl, hb, cap, vals, pn, hpn, ⟨hz, hnz⟩, hl⟩ | ⟨hne, sv', hl⟩
          · -- converted: `[slot punycode, ErrnoSlot eBlk eblkCur, arr hb, idna, rc, domain_len, type, domain, psl]`
            replace hS := St.flat_head (hre _ hl)
            clear hre hl
            simp only [List.cons_append, List.nil_append] at hS
            c_steps
            c_fn_name []
            c_steps
            -- Lend `arr hb` (idx 2) to `strlen`
            c_call_lend [] (⟨hb, 0, pn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
              (fun _ hl2 _ => (arr_cstr hl2 (i := 2) rfl ⟨rfl, rfl⟩ hpn hz hnz
                (fun _ _ hb' => PMem.union_some.mpr (.inl hb'))).fstr)
            c_open ⟨⟨r4, rfl, hr4⟩, hl⟩
            c_to_if
            rw [u64_arg'] at hS
            have hinit : ∀ j, j < pn + 1 → ∃ x, vals j = some x := by
              intro j hj
              by_cases hjn : j = pn
              · subst hjn; obtain ⟨x, hx, _⟩ := hz; exact ⟨_, hx⟩
              · obtain ⟨x, hx, _⟩ := hnz j (by omega); exact ⟨_, hx⟩
            -- Atoms: 0:len, 1:punycode, 2:ErrnoSlot, 3:arr hb, 4:idna, 5:rc, 6:domain_len, 7:type, 8:domain, 9:psl
            c_join (fun (a : IpsL pn) =>
              [slot _ _ _ _ (some (.int .u64 a.dl)), _, ErrnoSlot eBlk eblkCur, _, _, _, _, _, _, _])
              ⟨r4, by omega⟩
            · -- `lookup_suffix(psl, punycode, len, type)` lending `ErrnoSlot` (idx 2) & `arr hb` (idx 3)
              obtain ⟨pl, hpl⟩ := a
              dsimp only at hS
              c_steps
              c_fn_name []
              c_steps
              c_call_lend [] (⟨pb, po, hb, 0, (0 : Int).toNat + pn + 1⟩ : LsG)
                (fun _ hl => ⟨⟨_, _, rfl, Int.le_refl 0, by c_arg_norm; omega⟩, hl⟩)
                (fun _ hl2 hs => ⟨hctx.of_lent_slot hstCur hl2 (i := 2) rfl hs,
                  FSlice.of_fstr (arr_cstr hl2 (i := 3) rfl ⟨rfl, rfl⟩ hpn hz hnz
                    (fun _ _ hb' => PMem.union_some.mpr (.inl hb'))).fstr⟩)
              c_open ⟨⟨r5, rfl⟩, hl⟩
              c_steps
              c_fn_name []
              c_steps
              -- `free(punycode)` consuming `arr hb` (idx 3)
              c_call [3] () (fun _ hh =>
                let ⟨sz, hb'⟩ := arr_heapBlock (sep_emp_right.mp hh)
                .inr ⟨_, sz, rfl, hb'⟩)
              replace hS := hS.drop_emp (fun _ hh => hh)
              c_steps
              c_fn_name []
              c_steps
              c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
              c_open hl
              c_steps
              c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            · -- a trailing dot of the conversion
              c_steps
              · c_arr_read_from hinit
                obtain ⟨bv, rfl⟩ := hcan.int_cases
                c_steps
                · c_steps
                  c_joined ⟨_, by rw [toNat_dec64 r4 (by omega)]; omega⟩
                · c_steps
                  c_joined ⟨r4, by omega⟩
              · c_steps
                c_joined ⟨r4, by omega⟩
          · -- not converted
            replace hS := St.flat_head (hre _ hl)
            clear hre hl
            simp only [List.cons_append, List.nil_append] at hS
            c_steps
            · exact absurd (BitVec.eq_of_toInt_eq (hc.trans (by decide))) hne
            c_steps
            c_fn_name []
            c_steps
            c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            c_open hl
            c_steps
            c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        · -- ASCII: `return rc`
          replace hS := st_replace_atom_imp hS (i := 5) rfl
            (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
          dsimp only [replaceAt] at hS
          c_steps
          c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · -- `memchr`: a domain without a dot
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨b, od, od.toNat + (o + sn - od).toNat + 1, BitVec.ofInt 64 (dl.toNat : Int)⟩ : Libpsl.PslSafety.MemchrG)
          (fun _ hl => ⟨⟨_, rfl, by dsimp only; omega, by dsimp only; rw [u64_arg']; omega⟩, hl⟩)
          (fun _ hl2 hs => htail.lent_fslice hl2 (i := 5) rfl hs)
        c_open ⟨hrv, hl⟩
        rw [u64_arg'] at hrv
        rcases hrv with rfl | ⟨j, rfl, hj⟩
        · c_steps
          · replace hS := st_replace_atom_imp hS (i := 0) rfl
              (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
            dsimp only [replaceAt] at hS
            c_steps
            c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
          · c_steps
            c_joined ()
        · c_steps
          c_joined ()
    · -- the trailing dot
      c_steps
      · c_steps
        c_joined ⟨_, by rw [toNat_dec64 r (by omega)]; omega⟩
      all_goals
        c_steps
        c_joined ⟨r, by omega⟩
  · -- the leading dot
    c_steps
    · c_steps
      have hne : o ≠ o + sn := fun h => char_ne_zero hc (by decide) (hx0.mpr h)
      c_joined ⟨o + 1, by omega⟩
    · c_steps
      c_joined ⟨o, by omega⟩

theorem psl_is_public_suffix_errno_body (hL : Libpsl.PslSafety.Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (ΓErrno bBuiltin eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_is_public_suffix" pslTU_fn_psl_is_public_suffix
      (publicSuffixErrnoSpec bBuiltin eBlk eblk0 prog.tags) := by
  have hp1 := hL.proto_is_public_suffix
  have he1 := hL.no_enum "is_public_suffix" (by simp [callees])
  have hu1 := hL.unbound "psl_is_public_suffix" "is_public_suffix" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨pb, po, b, o, sn⟩ := g
  obtain ⟨⟨pv, dv, rfl, hpv, hdv⟩, hek, hep, hesz, hl⟩ := hpre
  dsimp only at hpv hdv
  rcases hpv with rfl | rfl
  · rcases hdv with rfl | rfl <;>
    · refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · rcases hdv with rfl | rfl
    · refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · obtain ⟨hctx, hstr⟩ := hro (by simp) (by simp)
      refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_fn_name []
      c_steps
      c_call [2] (⟨pb, po, b, o, sn, eblk0⟩ : IpsErrnoG)
        (fun _ hl => ⟨⟨_, rfl⟩, ErrnoStateBlk.refl hek hep hesz, hl⟩)
        (fun _ hs => ⟨hctx.mono hs, hstr.mono hs⟩)
      c_open ⟨⟨r, rfl⟩, hl⟩
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem psl_is_public_suffix2_errno_body (hL : Libpsl.PslSafety.Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (ΓErrno bBuiltin eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_is_public_suffix2" pslTU_fn_psl_is_public_suffix2
      (publicSuffix2ErrnoSpec bBuiltin eBlk eblk0 prog.tags) := by
  have hp1 := hL.proto_is_public_suffix
  have he1 := hL.no_enum "is_public_suffix" (by simp [callees])
  have hu1 := hL.unbound "psl_is_public_suffix2" "is_public_suffix" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨pb, po, b, o, sn⟩ : PslG := g
  obtain ⟨⟨pv, dv, ty, rfl, hpv, hdv⟩, hek, hep, hesz, hl⟩ := hpre
  dsimp only at hpv hdv
  rcases hpv with rfl | rfl
  · rcases hdv with rfl | rfl <;>
    · refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · rcases hdv with rfl | rfl
    · refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · obtain ⟨hctx, hstr⟩ := hro (by simp) (by simp)
      refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_fn_name []
      c_steps
      c_call [3] (⟨pb, po, b, o, sn, eblk0⟩ : IpsErrnoG)
        (fun _ hl => ⟨⟨_, rfl⟩, ErrnoStateBlk.refl hek hep hesz, hl⟩)
        (fun _ hs => ⟨hctx.mono hs, hstr.mono hs⟩)
      c_open ⟨⟨r, rfl⟩, hl⟩
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

end Bodies

/-! ## 4. Bodies: `psl_unregistrable_domain`, `psl_registrable_domain`, `psl_is_cookie_domain_acceptable` -/

section DomCookieBodies
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {bBuiltin eBlk : BlockId} {eblk0 : Block}

/-- Loop-2 atom for `psl_unregistrable_domain`: carries the current `eBlk` block with
`ErrnoStateBlk eblk0 blk` and, when `b = eBlk`, `ErrnoStrValid eblk0 o sn blk od`. -/
def ErrnoDomAtom (eBlk : BlockId) (eblk0 : Block) (b : BlockId) (o : Int) (sn : Nat)
    (od : Int) (h : PMem) : Prop :=
  ∃ blk, h = PMem.single eBlk blk ∧ ErrnoStateBlk eblk0 blk ∧
    (b = eBlk → ErrnoStrValid eblk0 o sn blk od)

/-- Loop-2 atom for `psl_registrable_domain`: carries the current `eBlk` block with
`ErrnoStateBlk eblk0 blk` and, when `b = eBlk`, `ErrnoStrValid` for both `od` and `rd`. -/
def ErrnoRegAtom (eBlk : BlockId) (eblk0 : Block) (b : BlockId) (o : Int) (sn : Nat)
    (od : Int) (rd : Val) (h : PMem) : Prop :=
  ∃ blk, h = PMem.single eBlk blk ∧ ErrnoStateBlk eblk0 blk ∧
    (b = eBlk → ErrnoStrValid eblk0 o sn blk od) ∧
    (rd = .null ∨
      ∃ i : Nat, rd = .ptr b (Int64.ofInt (o + i)) ∧
        (b ≠ eBlk → i ≤ sn) ∧
        (b = eBlk → ErrnoStrValid eblk0 o sn blk (o + i)))

private structure DomErrnoV (eBlk b : BlockId) (o : Int) (sn : Nat) where
  od : Int
  vp : Option Val
  nl : BitVec 32
  hlo : o ≤ od
  hhi : b ≠ eBlk → od ≤ o + sn

private structure RegErrnoV (eBlk b : BlockId) (o : Int) (sn : Nat) where
  od : Int
  vp : Option Val
  nl : BitVec 32
  rd : Val
  hlo : o ≤ od
  hhi : b ≠ eBlk → od ≤ o + sn

private theorem queryStr_of_dom {eBlk b : BlockId} {eblk0 blk : Block} {F : PMem}
    {o od : Int} {sn : Nat}
    (hstr : QueryStr eBlk eblk0 F b o sn)
    (hesz0 : eblk0.size = 4)
    (hlo : o ≤ od) (hhi : b ≠ eBlk → od ≤ o + sn)
    (hev : b = eBlk → ErrnoStrValid eblk0 o sn blk od) :
    ∃ snCur : Nat, QueryStr eBlk blk F b od snCur ∧
      (b ≠ eBlk → od + snCur = o + sn) ∧
      (b = eBlk → ∀ j : Nat, j < snCur → ErrnoStrValid eblk0 o sn blk (od + j + 1)) := by
  have ho := hstr.nonneg
  by_cases hb : b = eBlk
  · subst b
    have hsb0 : StrBlk eblk0 o.toNat sn := by
      rcases hstr.cases with ⟨hne, _⟩ | ⟨_, hs⟩
      · exact absurd rfl hne
      · exact hs
    obtain ⟨snCur, hsb, _, hstep⟩ := (hev rfl).strBlk ho hsb0 hesz0
    exact ⟨snCur, ⟨by omega, .inr ⟨rfl, hsb⟩⟩, fun hne => absurd rfl hne, fun _ => hstep⟩
  · have hf0 : FStr F b o sn := by
      rcases hstr.cases with ⟨_, hf⟩ | ⟨heq, _⟩
      · exact hf
      · exact absurd heq hb
    have hle := hhi hb
    exact ⟨(o + sn - od).toNat, ⟨by omega, .inl ⟨hb, hf0.tail hlo (by omega)⟩⟩,
      fun _ => by omega, fun heq => absurd heq hb⟩

private theorem strBlk_of_queryStr_eq {eBlk : BlockId} {eblk0 : Block} {F : PMem}
    {o : Int} {sn : Nat} (h : QueryStr eBlk eblk0 F eBlk o sn) : StrBlk eblk0 o.toNat sn := by
  rcases h.cases with ⟨hne, _⟩ | ⟨_, hs⟩
  · exact absurd rfl hne
  · exact hs

set_option maxHeartbeats 3000000 in
theorem psl_unregistrable_domain_errno_body (hL : Libpsl.PslSafety.Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (ΓErrno bBuiltin eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_unregistrable_domain"
      pslTU_fn_psl_unregistrable_domain (domainErrnoSpec bBuiltin eBlk eblk0 prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_strchr
  have hp3 := hL.proto_is_public_suffix
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "strchr" (by simp [callees])
  have he3 := hL.no_enum "is_public_suffix" (by simp [callees])
  have hu1 := hL.unbound "psl_unregistrable_domain" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "psl_unregistrable_domain" "strchr" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "psl_unregistrable_domain" "is_public_suffix" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨pb, po, b, o, sn⟩ : PslG := g
  obtain ⟨⟨pv, dv, rfl, hpv, hdv⟩, hek, hep, hesz, hl⟩ := hpre
  dsimp only at hpv hdv
  rcases hpv with rfl | rfl
  · rcases hdv with rfl | rfl <;>
    · refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨eblk0, by simpa [sepList, sep_emp_right, ExactErrno] using hl, ErrnoStateBlk.refl hek hep hesz, .inl rfl⟩)
  · rcases hdv with rfl | rfl
    · refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨eblk0, by simpa [sepList, sep_emp_right, ExactErrno] using hl, ErrnoStateBlk.refl hek hep hesz, .inl rfl⟩)
    · obtain ⟨hctx, hstr⟩ := hro (by simp) (by simp)
      have ho := hstr.nonneg
      refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_to_loop
      -- Atoms before Loop 2: 0:vp, 1:nl, 2:domain, 3:psl, 4:ExactErrno eBlk eblk0
      c_join (fun (a : DomV o sn) =>
        [slot _ _ _ _ a.vp, slot _ _ _ _ (some (.int .i32 a.nl)),
         slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _, ExactErrno eBlk eblk0])
        ⟨o, none, _, by omega⟩
      · -- after the scan: upgrade `ExactErrno` -> `ErrnoDomAtom` and enter Loop 2
        obtain ⟨od, vp, nl, hod0, hod1⟩ := a
        dsimp only at hS
        replace hS := st_replace_atom_imp (Q := ErrnoDomAtom eBlk eblk0 b o sn od) hS (i := 4) rfl
          (fun _ hh => ⟨eblk0, hh, ErrnoStateBlk.refl hek hep hesz,
            fun hb => ⟨hek, hep, hesz, .inl ⟨rfl, hod0, hod1⟩⟩⟩)
        dsimp only [replaceAt] at hS
        c_steps
        c_loop (fun (a : DomErrnoV eBlk b o sn) =>
          [slot _ _ _ _ a.vp, slot _ _ _ _ (some (.int .i32 a.nl)),
           slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _,
           ErrnoDomAtom eBlk eblk0 b o sn a.od])
          ⟨od, vp, nl, hod0, fun _ => hod1⟩
        obtain ⟨od, vp, nl, hodLo, hodHi⟩ := a
        dsimp only at hS
        obtain ⟨hE, hR, ⟨eblkCur, rfl, hstCur, hevCur⟩, hrest, hdE, hHE⟩ := hS.focus (i := 4) rfl
        have hS := St.of_replace (i := 4) (A' := ExactErrno eBlk eblkCur) rfl rfl hrest hdE hHE
        dsimp only [replaceAt] at hS
        obtain ⟨snCur, hqCur, hnotECur, _⟩ := queryStr_of_dom hstr hesz hodLo hodHi hevCur
        c_step_core
        c_steps
        c_fn_name []
        c_steps
        c_call [4] (⟨pb, po, b, od, snCur, eblkCur⟩ : IpsErrnoG)
          (fun _ hl => ⟨⟨_, rfl⟩, hstCur, hl⟩)
          (fun _ hs => ⟨hctx.mono hs, hqCur.mono hs⟩)
        c_open ⟨⟨r, rfl⟩, hl⟩
        -- Atoms: 0:ErrnoSlot eBlk eblkCur, 1:vp, 2:nl, 3:domain, 4:psl
        obtain ⟨eblkAfter, hstAfter, hS⟩ := st_open_errnoSlot hS (i := 0) rfl
        dsimp only [replaceAt] at hS
        have hst0After : ErrnoStateBlk eblk0 eblkAfter := hstCur.trans hstAfter
        have hevAfter : b = eBlk → ErrnoStrValid eblk0 o sn eblkAfter od := fun hb => by
          subst hb
          exact (hevCur rfl).advanceState ho (strBlk_of_queryStr_eq hstr) hesz hstAfter
        obtain ⟨snAfter, hqAfter, hnotEAfter, hstepAfter⟩ :=
          queryStr_of_dom hstr hesz hodLo hodHi hevAfter
        c_steps
        · -- not a public suffix: `strchr(domain, '.')` lending `ExactErrno eBlk eblkAfter` (idx 0)
          c_fn_name []
          c_steps
          c_call_lend [] (⟨b, od, snAfter, 46⟩ : StrChrG) (fun _ hl => ⟨rfl, hl⟩)
            (fun _ hl2 hs => hqAfter.lent_fstr hl2 (i := 0) rfl hs)
          c_open ⟨hrv, hl⟩
          rcases hrv with rfl | ⟨j, rfl, hj, hj'⟩
          · -- no dot left: `domain = NULL; break; return NULL;`
            c_steps
            c_exit (fun _ hl => ⟨eblkAfter, by simpa [sepList, sep_emp_right, ExactErrno] using hl, hst0After, .inl rfl⟩)
          · -- dot at `od + j` (`j < snAfter`): `domain++` stays in bounds
            have hjn := hj' (by decide)
            clear hj'
            c_steps
            replace hS := st_replace_atom_imp (Q := ErrnoDomAtom eBlk eblk0 b o sn (od + j + 1))
              hS (i := 0) rfl
              (fun _ hh => ⟨eblkAfter, hh, hst0After, fun hb => hstepAfter hb j hjn⟩)
            dsimp only [replaceAt] at hS
            exact ih ⟨od + j + 1, vp, nl, by omega, fun hne => by have := hnotEAfter hne; omega⟩
              _ _ (St.pick_all hS (by c_pick_all))
        · -- a public suffix: return `domain` (`od`)
          c_steps
          c_exit (fun _ hl => ⟨eblkAfter, by simpa [sepList, sep_emp_right, ExactErrno] using hl, hst0After,
            .inr ⟨(od - o).toNat, by dsimp only; rw [show o + ((od - o).toNat : Int) = od by omega],
              fun hne => by dsimp only; have := hodHi hne; omega,
              fun hb => by dsimp only; rw [show o + ((od - o).toNat : Int) = od by omega]; exact hevAfter hb⟩⟩)
      · -- the backwards scan (Loop 1): `ExactErrno eBlk eblk0` stays at idx 4 untouched
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hl2 hs => hstr.lent_fstr hl2 (i := 4) rfl hs)
        c_open ⟨⟨r, rfl, hr⟩, hl⟩
        c_steps
        c_loop (fun (a : ScanV o sn) =>
          [slot _ _ _ _ (some (.ptr b (Int64.ofInt a.op))), slot _ _ _ _ (some (.int .i32 a.nl)),
           _, _, ExactErrno eBlk eblk0])
          ⟨o + r.toNat, _, by omega, by decide⟩
        obtain ⟨op, nl, ⟨hop0, hop1⟩, hnl0, hnl1⟩ := a
        dsimp only at hS
        c_step_core
        c_steps
        · c_joined ⟨op, _, _, by omega⟩
        · c_steps
          refine ih ⟨op + -1, BitVec.ofInt 32 (nl.toInt + 1), ?_, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
          · omega
          · rw [bmod32_of_range (by omega) (by omega)] at hc
            rw [ofInt32_toInt_of_range (by omega)]
            omega
        · c_steps
          c_continue ⟨op + -1, nl, by omega, ⟨hnl0, hnl1⟩⟩
        · c_joined ⟨o, _, _, by omega⟩

set_option maxHeartbeats 3000000 in
theorem psl_registrable_domain_errno_body (hL : Libpsl.PslSafety.Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (ΓErrno bBuiltin eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_registrable_domain"
      pslTU_fn_psl_registrable_domain (domainErrnoSpec bBuiltin eBlk eblk0 prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_strchr
  have hp3 := hL.proto_is_public_suffix
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "strchr" (by simp [callees])
  have he3 := hL.no_enum "is_public_suffix" (by simp [callees])
  have hu1 := hL.unbound "psl_registrable_domain" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "psl_registrable_domain" "strchr" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "psl_registrable_domain" "is_public_suffix" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨pb, po, b, o, sn⟩ : PslG := g
  obtain ⟨⟨pv, dv, rfl, hpv, hdv⟩, hek, hep, hesz, hl⟩ := hpre
  dsimp only at hpv hdv
  rcases hpv with rfl | rfl
  · rcases hdv with rfl | rfl <;>
    · refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨eblk0, by simpa [sepList, sep_emp_right, ExactErrno] using hl, ErrnoStateBlk.refl hek hep hesz, .inl rfl⟩)
  · rcases hdv with rfl | rfl
    · refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨eblk0, by simpa [sepList, sep_emp_right, ExactErrno] using hl, ErrnoStateBlk.refl hek hep hesz, .inl rfl⟩)
    · obtain ⟨hctx, hstr⟩ := hro (by simp) (by simp)
      have ho := hstr.nonneg
      refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      · -- `*domain == '.'`: return NULL
        c_exit (fun _ hl => ⟨eblk0, by simpa [sepList, sep_emp_right, ExactErrno] using hl, ErrnoStateBlk.refl hek hep hesz, .inl rfl⟩)
      c_to_loop
      -- Atoms before Loop 2: 0:nl, 1:rd, 2:vp, 3:domain, 4:psl, 5:ExactErrno eBlk eblk0
      c_join (fun (a : RegV b o sn) =>
        [slot _ _ _ _ (some (.int .i32 a.nl)), slot _ _ _ _ (some a.rd), slot _ _ _ _ a.vp,
         slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _, ExactErrno eBlk eblk0])
        ⟨o, none, _, .null, by omega, .inl rfl⟩
      · -- after the scan: upgrade `ExactErrno` -> `ErrnoRegAtom` and enter Loop 2
        obtain ⟨od, vp, nl, rd, ⟨hod0, hod1⟩, hrd⟩ := a
        dsimp only at hS
        replace hS := st_replace_atom_imp (Q := ErrnoRegAtom eBlk eblk0 b o sn od rd) hS (i := 5) rfl
          (fun _ hh => ⟨eblk0, hh, ErrnoStateBlk.refl hek hep hesz,
            fun hb => ⟨hek, hep, hesz, .inl ⟨rfl, hod0, hod1⟩⟩,
            hrd.imp id (fun ⟨i, hrEq, hiLe⟩ => ⟨i, hrEq, fun _ => hiLe,
              fun _ => ⟨hek, hep, hesz, .inl ⟨rfl, by omega, by omega⟩⟩⟩)⟩)
        dsimp only [replaceAt] at hS
        c_steps
        c_loop (fun (a : RegErrnoV eBlk b o sn) =>
          [slot _ _ _ _ (some (.int .i32 a.nl)), slot _ _ _ _ (some a.rd), slot _ _ _ _ a.vp,
           slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _,
           ErrnoRegAtom eBlk eblk0 b o sn a.od a.rd])
          ⟨od, vp, nl, rd, hod0, fun _ => hod1⟩
        obtain ⟨od, vp, nl, rd, hodLo, hodHi⟩ := a
        dsimp only at hS
        obtain ⟨hE, hR, ⟨eblkCur, rfl, hstCur, hevCur, hrdCur⟩, hrest, hdE, hHE⟩ := hS.focus (i := 5) rfl
        have hS := St.of_replace (i := 5) (A' := ExactErrno eBlk eblkCur) rfl rfl hrest hdE hHE
        dsimp only [replaceAt] at hS
        obtain ⟨snCur, hqCur, _, _⟩ := queryStr_of_dom hstr hesz hodLo hodHi hevCur
        c_step_core
        c_steps
        c_fn_name []
        c_steps
        c_call [5] (⟨pb, po, b, od, snCur, eblkCur⟩ : IpsErrnoG)
          (fun _ hl => ⟨⟨_, rfl⟩, hstCur, hl⟩)
          (fun _ hs => ⟨hctx.mono hs, hqCur.mono hs⟩)
        c_open ⟨⟨r, rfl⟩, hl⟩
        -- Atoms: 0:ErrnoSlot eBlk eblkCur, 1:nl, 2:rd, 3:vp, 4:domain, 5:psl
        obtain ⟨eblkAfter, hstAfter, hS⟩ := st_open_errnoSlot hS (i := 0) rfl
        dsimp only [replaceAt] at hS
        have hst0After : ErrnoStateBlk eblk0 eblkAfter := hstCur.trans hstAfter
        have hevAfter : b = eBlk → ErrnoStrValid eblk0 o sn eblkAfter od := fun hb => by
          subst hb
          exact (hevCur rfl).advanceState ho (strBlk_of_queryStr_eq hstr) hesz hstAfter
        have hrdAfter : rd = .null ∨ ∃ i : Nat, rd = .ptr b (Int64.ofInt (o + i)) ∧
            (b ≠ eBlk → i ≤ sn) ∧ (b = eBlk → ErrnoStrValid eblk0 o sn eblkAfter (o + i)) := by
          rcases hrdCur with rfl | ⟨i, hreq, hi1, hi2⟩
          · exact .inl rfl
          · exact .inr ⟨i, hreq, hi1, fun hb => by
              subst hb; exact (hi2 rfl).advanceState ho (strBlk_of_queryStr_eq hstr) hesz hstAfter⟩
        obtain ⟨snAfter, hqAfter, hnotEAfter, hstepAfter⟩ :=
          queryStr_of_dom hstr hesz hodLo hodHi hevAfter
        c_steps
        · -- not a public suffix: `strchr(domain, '.')` lending `ExactErrno eBlk eblkAfter` (idx 0)
          c_fn_name []
          c_steps
          c_call_lend [] (⟨b, od, snAfter, 46⟩ : StrChrG) (fun _ hl => ⟨rfl, hl⟩)
            (fun _ hl2 hs => hqAfter.lent_fstr hl2 (i := 0) rfl hs)
          c_open ⟨hrv, hl⟩
          rcases hrv with rfl | ⟨j, rfl, hj, hj'⟩
          · -- no dot left: return `regdom`
            rcases hrdAfter with rfl | ⟨i, rfl, hi1, hi2⟩
            · c_steps
              c_exit (fun _ hl => ⟨eblkAfter, by simpa [sepList, sep_emp_right, ExactErrno] using hl, hst0After, .inl rfl⟩)
            · c_steps
              c_exit (fun _ hl => ⟨eblkAfter, by simpa [sepList, sep_emp_right, ExactErrno] using hl, hst0After, .inr ⟨i, rfl, hi1, hi2⟩⟩)
          · -- dot at `od + j` (`j < snAfter`): `regdom = domain; domain = p + 1`
            have hjn := hj' (by decide)
            clear hj'
            c_steps
            replace hS := st_replace_atom_imp
              (Q := ErrnoRegAtom eBlk eblk0 b o sn (od + j + 1) (.ptr b (Int64.ofInt od)))
              hS (i := 0) rfl
              (fun _ hh => ⟨eblkAfter, hh, hst0After,
                fun hb => hstepAfter hb j hjn,
                .inr ⟨(od - o).toNat, by rw [show o + ((od - o).toNat : Int) = od by omega],
                  fun hne => by have := hodHi hne; omega,
                  fun hb => by rw [show o + ((od - o).toNat : Int) = od by omega]; exact hevAfter hb⟩⟩)
            dsimp only [replaceAt] at hS
            have h1eq : (BitVec.ofInt 32 1).toInt = 1 := by decide
            rw [h1eq] at hS
            exact ih ⟨od + j + 1, _, nl, .ptr b (Int64.ofInt od), by omega,
              fun hne => by have := hnotEAfter hne; omega⟩ _ _ (St.pick_all hS (by c_pick_all))
        · -- a public suffix: return `regdom`
          rcases hrdAfter with rfl | ⟨i, rfl, hi1, hi2⟩
          · c_steps
            c_exit (fun _ hl => ⟨eblkAfter, by simpa [sepList, sep_emp_right, ExactErrno] using hl, hst0After, .inl rfl⟩)
          · c_steps
            c_exit (fun _ hl => ⟨eblkAfter, by simpa [sepList, sep_emp_right, ExactErrno] using hl, hst0After, .inr ⟨i, rfl, hi1, hi2⟩⟩)
      · -- the backwards scan (Loop 1): `ExactErrno eBlk eblk0` at idx 5 untouched
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hl2 hs => hstr.lent_fstr hl2 (i := 5) rfl hs)
        c_open ⟨⟨r, rfl, hr⟩, hl⟩
        c_steps
        c_loop (fun (a : ScanV o sn) =>
          [slot _ _ _ _ (some (.int .i32 a.nl)), _, slot _ _ _ _ (some (.ptr b (Int64.ofInt a.op))),
           _, _, ExactErrno eBlk eblk0])
          ⟨o + r.toNat, _, by omega, by decide⟩
        obtain ⟨op, nl, ⟨hop0, hop1⟩, hnl0, hnl1⟩ := a
        dsimp only at hS
        c_step_core
        c_steps
        · c_joined ⟨op, _, _, .null, by omega, .inl rfl⟩
        · c_steps
          refine ih ⟨op + -1, BitVec.ofInt 32 (nl.toInt + 1), ?_, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
          · omega
          · rw [bmod32_of_range (by omega) (by omega)] at hc
            rw [ofInt32_toInt_of_range (by omega)]
            omega
        · c_steps
          c_continue ⟨op + -1, nl, by omega, ⟨hnl0, hnl1⟩⟩
        · c_joined ⟨o, _, _, .null, by omega, .inl rfl⟩

set_option maxHeartbeats 4000000 in
theorem psl_is_cookie_domain_acceptable_errno_body (hL : Libpsl.PslSafety.Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (ΓErrno bBuiltin eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_is_cookie_domain_acceptable"
      pslTU_fn_psl_is_cookie_domain_acceptable (cookieErrnoSpec bBuiltin eBlk eblk0 prog.tags) := by
  have hp1 := hL.proto_strcmp
  have hp2 := hL.proto_isip
  have hp3 := hL.proto_strlen
  have hp4 := hL.proto_psl_unregistrable_domain
  have he1 := hL.no_enum "strcmp" (by simp [callees])
  have he2 := hL.no_enum "isip" (by simp [callees])
  have he3 := hL.no_enum "strlen" (by simp [callees])
  have he4 := hL.no_enum "psl_unregistrable_domain" (by simp [callees])
  have hu1 := hL.unbound "psl_is_cookie_domain_acceptable" "strcmp" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "psl_is_cookie_domain_acceptable" "isip" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "psl_is_cookie_domain_acceptable" "strlen" (by simp [callers]) (by simp [callees])
  have hu4 := hL.unbound "psl_is_cookie_domain_acceptable" "psl_unregistrable_domain" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨pb, po, bh, oh, nh, bc, oc, nc⟩ : CookieG := g
  obtain ⟨⟨pv, hv, cv, rfl, hpv, hhv, hcv⟩, hek, hep, hesz, hl⟩ := hpre
  dsimp only at hpv hhv hcv
  rcases hpv with rfl | rfl <;> rcases hhv with rfl | rfl <;> rcases hcv with rfl | rfl
  all_goals first
    | (refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
       intro m1 hS
       c_steps
       replace hS := st_replace_atom_imp hS (i := 0) rfl
         (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
       dsimp only [replaceAt] at hS
       c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩))
    | skip
  obtain ⟨hctx, hsh, hsc⟩ := hro (by simp) (by simp) (by simp)
  dsimp only at hctx hsh hsc
  have hoh := hsh.nonneg
  have hoc := hsc.nonneg
  have hbh := hsh.bound
  have hbc := hsc.bound
  refine body_enter (atoms0 := [ExactErrno eBlk eblk0]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  -- Atoms: 0:p, 1:hostname_length, 2:cookie_domain_length, 3:cookie_domain, 4:hostname, 5:psl, 6:ExactErrno
  c_loop (fun (a : CkV oc nc) =>
    [_, _, _, slot _ _ _ _ (some (.ptr bc (Int64.ofInt a.q))), _, _, ExactErrno eBlk eblk0])
    ⟨oc, by omega, by omega⟩
  obtain ⟨q, hq0, hq1⟩ := a
  dsimp only at hS
  c_step_core
  c_steps
  · have hne : q ≠ oc + nc := fun h => ck_char_ne_zero hc (by decide) (hx0.mpr h)
    c_continue ⟨q + 1, by omega, by omega⟩
  · have htc : QueryStr eBlk eblk0 F bc q (oc + nc - q).toNat :=
      hsc.tail (o' := q) (n' := (oc + nc - q).toNat) (by omega) (by omega)
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] (⟨bh, oh, nh, bc, q, (oc + nc - q).toNat⟩ : Libpsl.PslSafety.StrCmpG)
      (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 hs => ⟨hsh.lent_fstr hl2 (i := 6) rfl hs, htc.lent_fstr hl2 (i := 6) rfl hs⟩)
    c_open ⟨⟨r1, rfl⟩, hl⟩
    c_steps
    · replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] (⟨bh, oh, nh⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 hs => ⟨hsh.lent_fstr hl2 (i := 6) rfl hs⟩)
    c_open ⟨⟨r2, rfl⟩, hl⟩
    c_steps
    · replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] (⟨bc, q, (oc + nc - q).toNat⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 hs => htc.lent_fstr hl2 (i := 6) rfl hs)
    c_open ⟨⟨lc, rfl, hlc⟩, hl⟩
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] (⟨bh, oh, nh⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 hs => hsh.lent_fstr hl2 (i := 6) rfl hs)
    c_open ⟨⟨lh, rfl, hlh⟩, hl⟩
    c_steps
    · replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    simp only [u64_arg'] at hS
    have hlt : lc.toNat < lh.toNat := hc
    clear hc
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] (⟨bh, oh + ↑lh.toNat - ↑lc.toNat, lc.toNat, bc, q, (oc + nc - q).toNat⟩ : Libpsl.PslSafety.StrCmpG)
      (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 hs => ⟨(hsh.tail (o' := oh + ↑lh.toNat - ↑lc.toNat) (n' := lc.toNat)
        (by omega) (by omega)).lent_fstr hl2 (i := 6) rfl hs, htc.lent_fstr hl2 (i := 6) rfl hs⟩)
    c_open ⟨⟨r3, rfl⟩, hl⟩
    c_steps
    · -- a suffix of the host name after a dot: call `psl_unregistrable_domain` consuming `ExactErrno` (idx 6)
      c_fn_name []
      c_steps
      c_call [6] (⟨pb, po, bh, oh, nh⟩ : PslG)
        (fun _ hl => ⟨⟨_, _, rfl, .inr rfl, .inr rfl⟩, hek, hep, hesz, hl⟩)
        (fun _ hs _ _ => ⟨hctx.mono hs, hsh.mono hs⟩)
      obtain ⟨hD, ⟨eblkAfter, hDEq, hstAfter, hrv⟩, hre⟩ := hS.head_elim
      replace hS := hre (ExactErrno eBlk eblkAfter) hDEq
      clear hre hDEq
      -- Atoms: 0:ExactErrno eBlk eblkAfter, 1:p, 2:hostname_length, 3:cookie_domain_length, 4:cookie_domain, 5:hostname, 6:psl
      rcases hrv with rfl | ⟨j, rfl, hj1, hj2⟩
      · c_steps
        replace hS := st_replace_atom_imp hS (i := 0) rfl
          (fun _ hh => exactErrno_to_errnoSlot hstAfter hh)
        dsimp only [replaceAt] at hS
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · dsimp only at hj1 hj2
        obtain ⟨snAfter, hqAfter, _, _⟩ :=
          queryStr_of_dom hsh hesz (od := oh + ↑j) (by omega) (fun hne => by have := hj1 hne; omega) hj2
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨bh, oh + ↑j, snAfter⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hl2 hs => hqAfter.lent_fstr hl2 (i := 0) rfl hs)
        c_open ⟨⟨r5, rfl, hr5⟩, hl⟩
        c_steps
        · replace hS := st_replace_atom_imp hS (i := 0) rfl
            (fun _ hh => exactErrno_to_errnoSlot hstAfter hh)
          dsimp only [replaceAt] at hS
          c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        · c_steps
          replace hS := st_replace_atom_imp hS (i := 0) rfl
            (fun _ hh => exactErrno_to_errnoSlot hstAfter hh)
          dsimp only [replaceAt] at hS
          c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · c_steps
      replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · c_steps
      replace hS := st_replace_atom_imp hS (i := 0) rfl
        (fun _ hh => exactErrno_to_errnoSlot_self hek hep hesz hh)
      dsimp only [replaceAt] at hS
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

end DomCookieBodies

/-! ## 5. Full `TableValid` for `ΓErrno` & Unconditional `ApiCallSafeAt` for All 5 Query APIs -/

theorem query_errno_tableValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {G : PMem} {bBuiltin eBlk : BlockId} {eblk0 : Block}
    {obs : String} {Q : Val → Mem → OSState → Prop}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hobs : obs ∉ queryExtSyms)
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)) :
    ∀ n, TableValid prog strictPointerConfig
      (withObserver (restrictExtErrnoGlobal ext queryExtSyms eBlk) obs Q) G
      (ΓErrno bBuiltin eBlk eblk0 prog.tags) n := by
  have h47 := psl_all47_runtime_tableValid (eBlk := eBlk) (obs := obs) (Q := Q)
    init hRT hobs hGlL hGlLS hGlP
  have hL := pslLinked_allFiles init
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hneMalloc : "malloc" ≠ obs := fun heq => hobs (heq ▸ by simp [queryExtSyms])
  have hmalloc : ∀ n, FnValid prog strictPointerConfig
      (withObserver (restrictExtErrnoGlobal ext queryExtSyms eBlk) obs Q) G n
      "malloc" (mallocErrnoSlotSpec eBlk) :=
    malloc_errnoSlot_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ hneMalloc] at h
        simp only [restrictExtErrnoGlobal, show "malloc" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact ⟨h.1, (hRT.coreLibc.malloc args m os (.ok ret m' os')).mp h.2.2⟩)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ hneMalloc] at h
        simp only [restrictExtErrnoGlobal, show "malloc" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.malloc args m os .ub).mp h.2.2)
  have fnValid_of_ih : ∀ {f : String} {fn : FnDef} {S : FnSpec} {n : Nat},
      prog.fns f = some fn → FnDefOK fn S →
      (∀ k < n, BodyValid prog strictC17
        (withObserver (restrictExtErrnoGlobal ext queryExtSyms eBlk) obs Q) G k f fn S) →
      FnValid prog strictC17
        (withObserver (restrictExtErrnoGlobal ext queryExtSyms eBlk) obs Q) G n f S := by
    intro f fn S n hfn hok hb
    cases n with
    | zero => exact FnValid.zero f S
    | succ k => exact fnValid_succ_of_body hfn hok (fun j hj => hb j (Nat.lt_succ_of_le hj))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f S hS
    unfold ΓErrno at hS
    split at hS
    · cases hS; exact hmalloc n
    · cases hS
      exact fnValid_of_ih (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
        (fun k hk => psl_strdup_errno_body hL k (ih k hk))
    · cases hS
      exact fnValid_of_ih (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
        (fun k hk => psl_idna_toASCII_errno_body hL k (ih k hk))
    · cases hS
      exact fnValid_of_ih (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
        (fun k hk => is_public_suffix_errno_body hL k (ih k hk))
    · cases hS
      exact fnValid_of_ih (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
        (fun k hk => psl_is_public_suffix_errno_body hL k (ih k hk))
    · cases hS
      exact fnValid_of_ih (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
        (fun k hk => psl_is_public_suffix2_errno_body hL k (ih k hk))
    · cases hS
      exact fnValid_of_ih (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
        (fun k hk => psl_unregistrable_domain_errno_body hL k (ih k hk))
    · cases hS
      exact fnValid_of_ih (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
        (fun k hk => psl_registrable_domain_errno_body hL k (ih k hk))
    · cases hS
      exact fnValid_of_ih (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
        (fun k hk => psl_is_cookie_domain_acceptable_errno_body hL k (ih k hk))
    · exact h47 n f S hS

private theorem query_errno_adequacy {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {fnName : String} {S : FnSpec}
    {args : List Val} {s0 : RunState} {bBuiltin : BlockId} {eblk0 : Block} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hG_ok : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ b ≠ view.errnoBlock)
    (he0 : m.blocks view.errnoBlock = some eblk0)
    (he0k : eblk0.kind = .global)
    (hf : ΓErrno bBuiltin view.errnoBlock eblk0 prog.tags fnName = some S)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (herrno : os.errnoBlk = view.errnoBlock)
    (htyped : ArgsWellTyped S.paramTys args)
    (hcs : callState prog gEnv m os fnName args = some s0)
    (g : S.ghost)
    (hSpre : S.pre g args (PMem.single view.errnoBlock eblk0))
    (hSro : S.ro g args (frameOutside m (Contract.freshErrno view m)))
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      RetPost S g args (frameOutside m (Contract.freshErrno view m)) ret m' ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ queryExtSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig
        (withObserver (restrictExtErrnoGlobal ext queryExtSyms view.errnoBlock) obs Q) G
        (ΓErrno bBuiltin view.errnoBlock eblk0 prog.tags) n :=
    fun obs Q hnr =>
      query_errno_tableValid init hRT (fun hm => hnr (List.mem_append_right _ hm)) hGlL hGlLS hGlP
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]; exact coerceCallArgs_of_valHasCTy m htyped.1 hparamKind htyped.2
  let allowed := Contract.freshErrno view m
  let F := frameOutside m allowed
  have hH : Holds m (PMem.single view.errnoBlock eblk0) F := by
    refine ⟨fun x => ?_, fun x bx hmem => ?_⟩
    · by_cases hx : x = view.errnoBlock
      · subst hx; exact .inr (frameOutside_of_allowed (Or.inr rfl))
      · exact .inl (by simp [PMem.single, hx])
    · rcases hmem with h1 | h2
      · by_cases hx : x = view.errnoBlock
        · subst hx; rw [PMem.single_self] at h1; cases h1; exact he0
        · simp [PMem.single, hx] at h1
      · exact (holds_frameOutside (m := m) (allowed := allowed) (h := PMem.empty)
          (fun _ _ hb => by cases hb)).2 x bx (.inr h2)
  have hGSub : PMem.Sub G F := sub_frameOutside (fun b blk hb => by
    obtain ⟨hmb, hne⟩ := hG_ok b blk hb
    exact ⟨hmb, by simp [allowed, Contract.freshErrno, hmb, hne]⟩)
  have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
  obtain ⟨hsafe_r, hres_r⟩ := tableValid_adequacy
    (cfg := strictPointerConfig)
    (ext := restrictExtErrnoGlobal ext queryExtSyms view.errnoBlock)
    (G := G) (Γ := ΓErrno bBuiltin view.errnoBlock eblk0 prog.tags) (f := fnName) (S := S)
    reserved hundefR hΓR hf hd rfl hco hSpre hSro hH hGSub hret
  have hExtInv := runtime_queryExt_inv (eBlk := view.errnoBlock) hRT
  have hgl_e : GlobalAt view.errnoBlock m := ⟨eblk0, he0, he0k⟩
  have hstar_lift : ∀ s, Star (Step prog strictPointerConfig ext) s0 s →
      Star (Step prog strictPointerConfig (restrictExtErrnoGlobal ext queryExtSyms view.errnoBlock)) s0 s ∧
      (∀ ret m' os', s = .returned ret m' os' → os'.errnoBlk = view.errnoBlock) := by
    intro s hstar
    obtain ⟨hr, hos, _⟩ := star_restrictExtErrnoGlobal_of_safe hExtInv hsafe_r
      (by unfold callState at hcs; rw [hproto] at hcs; simp only [bind, Option.bind, pure, Pure.pure] at hcs
          cases hrev : args.reverse <;> rw [hrev] at hcs <;>
          · simp only [Option.some.injEq] at hcs; subst s0; intro _ h; cases h; exact herrno)
      (by unfold callState at hcs; rw [hproto] at hcs; simp only [bind, Option.bind, pure, Pure.pure] at hcs
          cases hrev : args.reverse <;> rw [hrev] at hcs <;>
          · simp only [Option.some.injEq] at hcs; subst s0; intro _ h; cases h; exact hgl_e)
      hstar
    exact ⟨hr, fun _ _ _ heq => by subst heq; exact hos _ rfl⟩
  refine ⟨fun s' hstar => hsafe_r s' (hstar_lift s' hstar).1,
    fun ret m' os' hstar => ?_⟩
  obtain ⟨hstar_r, hret_os⟩ := hstar_lift (.returned ret m' os') hstar
  have hretPost := hres_r ret m' os' hstar_r
  refine ⟨hret_os ret m' os' rfl, hretPost, ?_, ?_⟩
  · intro b hsome hnot
    obtain ⟨_, h', _, hH', _⟩ := hretPost
    exact holds_frameOutside_preexisting hH' b hsome hnot
  · intro b _ hnone _ hnot
    exact absurd (.inl (by simp [hnone])) hnot

private theorem queryStr_of_cString {m : Mem} {view : Libpsl.Contract.ApiView} {eblk0 : Block}
    {b : BlockId} {o : Int64}
    (he0 : m.blocks view.errnoBlock = some eblk0)
    (hcs : C99.Spec.CString m (.ptr b o)) :
    ∃ sn, QueryStr view.errnoBlock eblk0 (frameOutside m (Contract.freshErrno view m)) b o.toInt sn := by
  obtain ⟨b', o', n, hptr, hsl⟩ := hcs
  cases hptr
  have ⟨blk, hmb⟩ : ∃ blk, m.blocks b = some blk := by
    unfold Mem.strlenAt at hsl
    cases h : m.blocks b with
    | none => simp [h] at hsl
    | some blk => exact ⟨blk, rfl⟩
  by_cases hb : b = view.errnoBlock
  · subst b
    rw [he0] at hmb; cases hmb
    obtain ⟨sn, ⟨ho, blk', hSing, hsb⟩, _⟩ := fstr_of_cString (F := PMem.single view.errnoBlock eblk0)
      he0 (PMem.single_self _ _) ⟨view.errnoBlock, o, n, rfl, hsl⟩
    rw [PMem.single_self] at hSing; cases hSing
    exact ⟨sn, ho, .inr ⟨rfl, hsb⟩⟩
  · have hFb : frameOutside m (Contract.freshErrno view m) b = some blk := by
      rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hb]), hmb]
    obtain ⟨sn, hfstr, _⟩ := fstr_of_cString hmb hFb ⟨b, o, n, rfl, hsl⟩
    exact ⟨sn, hfstr.1, .inl ⟨hb, hfstr⟩⟩

private theorem cString_of_domainRetErrno {m' : Mem} {view : Libpsl.Contract.ApiView}
    {eblk0 : Block} {h' : PMem} {b : BlockId} {o : Int} {sn : Nat} {rv : Val}
    (hesz0 : eblk0.size = 4)
    (hstr : QueryStr view.errnoBlock eblk0 (frameOutside m (Contract.freshErrno view m)) b o sn)
    (hH' : Holds m' h' (frameOutside m (Contract.freshErrno view m)))
    (hdom : DomainRetErrno view.errnoBlock eblk0 b o sn rv h') :
    ErrnoGlobal4 view.errnoBlock m' ∧ (rv = .null ∨ C99.Spec.CString m' rv) := by
  obtain ⟨eblk', rfl, hst', hrv⟩ := hdom
  have hme' : m'.blocks view.errnoBlock = some eblk' := hH'.block (PMem.single_self _ _)
  refine ⟨⟨eblk', hme', hst'.1, hst'.2.1, hst'.2.2.1⟩, ?_⟩
  rcases hrv with rfl | ⟨j, rfl, hj1, hj2⟩
  · exact .inl rfl
  · by_cases hb : b = view.errnoBlock
    · subst b
      have hsb0 := strBlk_of_queryStr_eq hstr
      obtain ⟨sn', hsb', _, _⟩ := (hj2 rfl).strBlk hstr.nonneg hsb0 hesz0
      have hF' : FStr (PMem.single view.errnoBlock eblk') view.errnoBlock (o + j) sn' :=
        ⟨by have := hstr.nonneg; omega, eblk', PMem.single_self _ _, hsb'⟩
      have hHswap : Holds m' PMem.empty (PMem.single view.errnoBlock eblk') :=
        ⟨fun _ => .inl rfl, fun x bx hx => by
          rcases hx with h1 | h2
          · cases h1
          · exact hH'.2 x bx (.inl h2)⟩
      exact .inr (cString_of_fstr hHswap hF')
    · rcases hstr.cases with ⟨_, hf⟩ | ⟨heq, _⟩
      · exact .inr (cString_of_fstr hH' (hf.tail (o' := o + j) (n' := sn - j) (by omega) (by have := hj1 hb; omega)))
      · exact absurd heq hb

/-- Unconditional `ApiCallSafeAt` (plus `ErrnoGlobal4` preservation) for `psl_is_public_suffix`. -/
theorem psl_is_public_suffix_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_is_public_suffix_contract ∧
    (∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_is_public_suffix_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_is_public_suffix_contract.paramTys args →
      callState prog gEnv m os "psl_is_public_suffix" args = some s0 →
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        ErrnoGlobal4 view.errnoBlock m') := by
  obtain ⟨eblk0, he0, he0k, he0p, he0sz⟩ := he4
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  suffices hmain : ∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_is_public_suffix_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_is_public_suffix_contract.paramTys args →
      callState prog gEnv m os "psl_is_public_suffix" args = some s0 →
      Safe prog strictPointerConfig ext s0 ∧
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        os'.errnoBlk = view.errnoBlock ∧
        ErrnoGlobal4 view.errnoBlock m' ∧
        psl_is_public_suffix_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
        FramePreserved m m' (psl_is_public_suffix_contract.modSet prog.tags (fun _ => False) view m args) by
    exact ⟨fun os args s0 he hp ht hc =>
      let ⟨hs, hr⟩ := hmain os args s0 he hp ht hc
      ⟨hs, fun r m' o' hst => let ⟨h1, _, h3, h4⟩ := hr r m' o' hst; ⟨h1, h3, h4⟩⟩,
      fun os args s0 he hp ht hc r m' o' hst => ((hmain os args s0 he hp ht hc).2 r m' o' hst).2.1⟩
  intro os args s0 herrno hpre htyped hcs
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 pslP pv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
  have hdv := valHasCTy_ptr_cases (htyped.2 strP dv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv) := by
    simpa [psl_is_public_suffix_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hGex : ∃ g : PslG,
      (publicSuffixErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags).pre g [pv, dv]
        (PMem.single view.errnoBlock eblk0) ∧
      (publicSuffixErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags).ro g [pv, dv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, rfl, .inl rfl, .inl rfl⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun h _ => absurd rfl h⟩
      · exact ⟨⟨0, 0, b, o.toInt, 0⟩,
          ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun h _ => absurd rfl h⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨pb, po, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, rfl, .inr rfl, .inl rfl⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun _ h => absurd rfl h⟩
      · have hctx := hpre'.1.resolve_left (by simp)
        obtain ⟨sn, hstr⟩ := queryStr_of_cString he0 (hpre'.2.resolve_left (by simp))
        exact ⟨⟨pb, po, b, o.toInt, sn⟩,
          ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun _ _ => ⟨fun blk hst => queryCtxOk_with_errnoSlot init hviewBuilt he0 he0sz he0k hst hctx, hstr⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_errno_adequacy init hRT hGlL hGlLS hGlP hG_ok he0 he0k
    (S := publicSuffixErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [publicSuffixErrnoSpec, pslP, strP, CTy.unqual])
    herrno htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, hSlot⟩, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  obtain ⟨eblk', rfl, hst'⟩ : ErrnoSlot view.errnoBlock eblk0 h' := sep_emp_right.mp hSlot
  have he4' : ErrnoGlobal4 view.errnoBlock m' :=
    ⟨eblk', hH'.block (PMem.single_self _ _), hst'.1, hst'.2.1, hst'.2.2.1⟩
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
  exact ⟨hos', he4', by simp [psl_is_public_suffix_contract], by simpa [psl_is_public_suffix_contract] using hframe⟩

/-- Unconditional `ApiCallSafeAt` (plus `ErrnoGlobal4` preservation) for `psl_is_public_suffix2`. -/
theorem psl_is_public_suffix2_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_is_public_suffix2_contract ∧
    (∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_is_public_suffix2_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_is_public_suffix2_contract.paramTys args →
      callState prog gEnv m os "psl_is_public_suffix2" args = some s0 →
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        ErrnoGlobal4 view.errnoBlock m') := by
  obtain ⟨eblk0, he0, he0k, he0p, he0sz⟩ := he4
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  suffices hmain : ∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_is_public_suffix2_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_is_public_suffix2_contract.paramTys args →
      callState prog gEnv m os "psl_is_public_suffix2" args = some s0 →
      Safe prog strictPointerConfig ext s0 ∧
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        os'.errnoBlk = view.errnoBlock ∧
        ErrnoGlobal4 view.errnoBlock m' ∧
        psl_is_public_suffix2_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
        FramePreserved m m' (psl_is_public_suffix2_contract.modSet prog.tags (fun _ => False) view m args) by
    exact ⟨fun os args s0 he hp ht hc =>
      let ⟨hs, hr⟩ := hmain os args s0 he hp ht hc
      ⟨hs, fun r m' o' hst => let ⟨h1, _, h3, h4⟩ := hr r m' o' hst; ⟨h1, h3, h4⟩⟩,
      fun os args s0 he hp ht hc r m' o' hst => ((hmain os args s0 he hp ht hc).2 r m' o' hst).2.1⟩
  intro os args s0 herrno hpre htyped hcs
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | ⟨tv, _ | _⟩⟩⟩ <;>
    try (simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 pslP pv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  have hdv := valHasCTy_ptr_cases (htyped.2 strP dv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  obtain ⟨tyv, rfl⟩ := valHasCTy_i32_cases (htyped.2 (.int .i32) tv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv) := by
    simpa [psl_is_public_suffix2_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hGex : ∃ g : PslG,
      (publicSuffix2ErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags).pre g [pv, dv, .int .i32 tyv]
        (PMem.single view.errnoBlock eblk0) ∧
      (publicSuffix2ErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags).ro g [pv, dv, .int .i32 tyv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, tyv, rfl, .inl rfl, .inl rfl⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun h _ => absurd rfl h⟩
      · exact ⟨⟨0, 0, b, o.toInt, 0⟩,
          ⟨⟨.null, .ptr b o, tyv, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun h _ => absurd rfl h⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨pb, po, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, tyv, rfl, .inr rfl, .inl rfl⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun _ h => absurd rfl h⟩
      · have hctx := hpre'.1.resolve_left (by simp)
        obtain ⟨sn, hstr⟩ := queryStr_of_cString he0 (hpre'.2.resolve_left (by simp))
        exact ⟨⟨pb, po, b, o.toInt, sn⟩,
          ⟨⟨.ptr pb po, .ptr b o, tyv, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun _ _ => ⟨fun blk hst => queryCtxOk_with_errnoSlot init hviewBuilt he0 he0sz he0k hst hctx, hstr⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_errno_adequacy init hRT hGlL hGlLS hGlP hG_ok he0 he0k
    (S := publicSuffix2ErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [publicSuffix2ErrnoSpec, pslP, strP, CTy.unqual])
    herrno htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, hSlot⟩, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  obtain ⟨eblk', rfl, hst'⟩ : ErrnoSlot view.errnoBlock eblk0 h' := sep_emp_right.mp hSlot
  have he4' : ErrnoGlobal4 view.errnoBlock m' :=
    ⟨eblk', hH'.block (PMem.single_self _ _), hst'.1, hst'.2.1, hst'.2.2.1⟩
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
  exact ⟨hos', he4', by simp [psl_is_public_suffix2_contract], by simpa [psl_is_public_suffix2_contract] using hframe⟩

private theorem domain_errno_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    {fnName : String}
    (hfn : fnName = "psl_unregistrable_domain" ∨ fnName = "psl_registrable_domain")
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : ∃ pv dv, args = [pv, dv] ∧
      (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv))
    (htyped : ArgsWellTyped [pslP, strP] args)
    (hcs : callState prog gEnv m os fnName args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      ErrnoGlobal4 view.errnoBlock m' ∧
      (ret = .null ∨ C99.Spec.CString m' ret) ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨pv, dv, rfl, hpPre, hdPre⟩ := hpre
  have hpv := valHasCTy_ptr_cases (htyped.2 pslP pv (by simp))
  have hdv := valHasCTy_ptr_cases (htyped.2 strP dv (by simp))
  rcases hdv with rfl | ⟨b, o, rfl⟩
  · obtain ⟨hsafe, hres⟩ := domain_null_adequacy hfn init hpv htyped hcs
    refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
    obtain ⟨rfl, rfl, hframe⟩ := hres ret m' os' hstar
    obtain ⟨eblk0, he0, he0k, he0p, he0sz⟩ := he4
    have he0' : m'.blocks view.errnoBlock = some eblk0 :=
      (hframe.1 view.errnoBlock (by simp [he0]) id).trans he0
    refine ⟨herrno, ⟨eblk0, he0', he0k, he0p, he0sz⟩, .inl rfl, ?_, ?_⟩
    · intro x hsome _; exact hframe.1 x hsome id
    · intro x _ hnone _ hnot; exact absurd (.inl (by simp [hnone])) hnot
  · obtain ⟨eblk0, he0, he0k, he0p, he0sz⟩ := he4
    obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
      init_all_query_globals init hview hkept
    have hpt := VCGen.Call.initProg_progOfTUs init
    let F := frameOutside m (Contract.freshErrno view m)
    obtain ⟨sn, hstr⟩ := queryStr_of_cString he0 (hdPre.resolve_left (by simp))
    have hGex : ∃ g : PslG, g.b = b ∧ g.o = o.toInt ∧ g.n = sn ∧
        (domainErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags).pre g [pv, .ptr b o]
          (PMem.single view.errnoBlock eblk0) ∧
        (domainErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags).ro g [pv, .ptr b o] F := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · exact ⟨⟨0, 0, b, o.toInt, sn⟩, rfl, rfl, rfl,
          ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun h _ => absurd rfl h⟩
      · have hctx := hpPre.resolve_left (by simp)
        exact ⟨⟨pb, po, b, o.toInt, sn⟩, rfl, rfl, rfl,
          ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
          fun _ _ => ⟨fun blk hst => queryCtxOk_with_errnoSlot init hviewBuilt he0 he0sz he0k hst hctx, hstr⟩⟩
    obtain ⟨g, hgb, hgo, hgn, hSpre, hSro⟩ := hGex
    let S := domainErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags
    have hlookupS : ΓErrno bBuiltin view.errnoBlock eblk0 prog.tags fnName = some S := by
      rcases hfn with rfl | rfl <;> rfl
    have hprotoS : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic) := by
      rw [hpt.2.2.1]; rcases hfn with rfl | rfl <;> rfl
    have hretCast : ∀ rv h' m', S.post g [pv, .ptr b o] rv h' →
        S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv := by
      rintro rv h' m' ⟨_, _, _, hrv⟩
      refine .inr ⟨rv, castVal_ptr_self ?_⟩
      rcases hrv with rfl | ⟨j, rfl, _, _⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    obtain ⟨hsafe, hres⟩ := query_errno_adequacy init hRT hGlL hGlLS hGlP hG_ok he0 he0k
      hlookupS hprotoS rfl
      (by simp [S, domainErrnoSpec, pslP, strP, CTy.unqual])
      herrno htyped hcs g hSpre hSro hretCast
    refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
    obtain ⟨hos', ⟨rv, h', hdom, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
    dsimp only [S, domainErrnoSpec] at hdom
    have hrvPtr : rv = .null ∨ ∃ b' o', rv = .ptr b' o' := by
      obtain ⟨_, _, _, hrv⟩ := hdom
      rcases hrv with rfl | ⟨j, rfl, _, _⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    have hretEq : ret = rv := by
      have hcast' : castVal m' strP rv = some ret := hcast
      rw [castVal_ptr_self hrvPtr] at hcast'
      exact (Option.some.inj hcast').symm
    subst hretEq
    rw [hgb, hgo, hgn] at hdom
    obtain ⟨he4', hcsM'⟩ := cString_of_domainRetErrno he0sz hstr hH' hdom
    exact ⟨hos', he4', hcsM', hframe⟩

/-- Unconditional `ApiCallSafeAt` (plus `ErrnoGlobal4` preservation) for `psl_unregistrable_domain`. -/
theorem psl_unregistrable_domain_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_unregistrable_domain_contract ∧
    (∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_unregistrable_domain_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_unregistrable_domain_contract.paramTys args →
      callState prog gEnv m os "psl_unregistrable_domain" args = some s0 →
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        ErrnoGlobal4 view.errnoBlock m') := by
  suffices hmain : ∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_unregistrable_domain_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_unregistrable_domain_contract.paramTys args →
      callState prog gEnv m os "psl_unregistrable_domain" args = some s0 →
      Safe prog strictPointerConfig ext s0 ∧
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        os'.errnoBlk = view.errnoBlock ∧
        ErrnoGlobal4 view.errnoBlock m' ∧
        psl_unregistrable_domain_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
        FramePreserved m m' (psl_unregistrable_domain_contract.modSet prog.tags (fun _ => False) view m args) by
    exact ⟨fun os args s0 he hp ht hc =>
      let ⟨hs, hr⟩ := hmain os args s0 he hp ht hc
      ⟨hs, fun r m' o' hst => let ⟨h1, _, h3, h4⟩ := hr r m' o' hst; ⟨h1, h3, h4⟩⟩,
      fun os args s0 he hp ht hc r m' o' hst => ((hmain os args s0 he hp ht hc).2 r m' o' hst).2.1⟩
  intro os args s0 herrno hpre htyped hcs
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain] at hlen)
  have hpre' : ∃ pv' dv', [pv, dv] = [pv', dv'] ∧
      (pv' = .null ∨ Contract.contextValid prog.tags view m pv') ∧
      (dv' = .null ∨ C99.Spec.CString m dv') :=
    ⟨pv, dv, rfl, by simpa [psl_unregistrable_domain_contract] using hpre⟩
  obtain ⟨hsafe, hres⟩ := domain_errno_api_safe (.inl rfl) init hRT hview hkept he4 herrno hpre' htyped hcs
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', he4', hcsM', hframe⟩ := hres ret m' os' hstar
  exact ⟨hos', he4', by simpa [psl_unregistrable_domain_contract] using hcsM',
    by simpa [psl_unregistrable_domain_contract] using hframe⟩

/-- Unconditional `ApiCallSafeAt` (plus `ErrnoGlobal4` preservation) for `psl_registrable_domain`. -/
theorem psl_registrable_domain_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_registrable_domain_contract ∧
    (∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_registrable_domain_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_registrable_domain_contract.paramTys args →
      callState prog gEnv m os "psl_registrable_domain" args = some s0 →
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        ErrnoGlobal4 view.errnoBlock m') := by
  suffices hmain : ∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_registrable_domain_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_registrable_domain_contract.paramTys args →
      callState prog gEnv m os "psl_registrable_domain" args = some s0 →
      Safe prog strictPointerConfig ext s0 ∧
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        os'.errnoBlk = view.errnoBlock ∧
        ErrnoGlobal4 view.errnoBlock m' ∧
        psl_registrable_domain_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
        FramePreserved m m' (psl_registrable_domain_contract.modSet prog.tags (fun _ => False) view m args) by
    exact ⟨fun os args s0 he hp ht hc =>
      let ⟨hs, hr⟩ := hmain os args s0 he hp ht hc
      ⟨hs, fun r m' o' hst => let ⟨h1, _, h3, h4⟩ := hr r m' o' hst; ⟨h1, h3, h4⟩⟩,
      fun os args s0 he hp ht hc r m' o' hst => ((hmain os args s0 he hp ht hc).2 r m' o' hst).2.1⟩
  intro os args s0 herrno hpre htyped hcs
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain] at hlen)
  have hpre' : ∃ pv' dv', [pv, dv] = [pv', dv'] ∧
      (pv' = .null ∨ Contract.contextValid prog.tags view m pv') ∧
      (dv' = .null ∨ C99.Spec.CString m dv') :=
    ⟨pv, dv, rfl, by simpa [psl_registrable_domain_contract] using hpre⟩
  obtain ⟨hsafe, hres⟩ := domain_errno_api_safe (.inr rfl) init hRT hview hkept he4 herrno hpre' htyped hcs
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', he4', hcsM', hframe⟩ := hres ret m' os' hstar
  exact ⟨hos', he4', by simpa [psl_registrable_domain_contract] using hcsM',
    by simpa [psl_registrable_domain_contract] using hframe⟩

/-- Unconditional `ApiCallSafeAt` (plus `ErrnoGlobal4` preservation) for `psl_is_cookie_domain_acceptable`. -/
theorem psl_is_cookie_domain_acceptable_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_is_cookie_domain_acceptable_contract ∧
    (∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_is_cookie_domain_acceptable_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_is_cookie_domain_acceptable_contract.paramTys args →
      callState prog gEnv m os "psl_is_cookie_domain_acceptable" args = some s0 →
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        ErrnoGlobal4 view.errnoBlock m') := by
  obtain ⟨eblk0, he0, he0k, he0p, he0sz⟩ := he4
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  suffices hmain : ∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_is_cookie_domain_acceptable_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_is_cookie_domain_acceptable_contract.paramTys args →
      callState prog gEnv m os "psl_is_cookie_domain_acceptable" args = some s0 →
      Safe prog strictPointerConfig ext s0 ∧
      ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
        os'.errnoBlk = view.errnoBlock ∧
        ErrnoGlobal4 view.errnoBlock m' ∧
        psl_is_cookie_domain_acceptable_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
        FramePreserved m m' (psl_is_cookie_domain_acceptable_contract.modSet prog.tags (fun _ => False) view m args) by
    exact ⟨fun os args s0 he hp ht hc =>
      let ⟨hs, hr⟩ := hmain os args s0 he hp ht hc
      ⟨hs, fun r m' o' hst => let ⟨h1, _, h3, h4⟩ := hr r m' o' hst; ⟨h1, h3, h4⟩⟩,
      fun os args s0 he hp ht hc r m' o' hst => ((hmain os args s0 he hp ht hc).2 r m' o' hst).2.1⟩
  intro os args s0 herrno hpre htyped hcs
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨hv, _ | ⟨cv, _ | _⟩⟩⟩ <;>
    try (simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 pslP pv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  have hhv := valHasCTy_ptr_cases (htyped.2 strP hv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  have hcv := valHasCTy_ptr_cases (htyped.2 strP cv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (hv = .null ∨ C99.Spec.CString m hv) ∧ (cv = .null ∨ C99.Spec.CString m cv) := by
    simpa [psl_is_cookie_domain_acceptable_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hGex : ∃ g : CookieG,
      (cookieErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags).pre g [pv, hv, cv]
        (PMem.single view.errnoBlock eblk0) ∧
      (cookieErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags).ro g [pv, hv, cv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hhv with rfl | ⟨bh, oh, rfl⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, .null, rfl, .inl rfl, .inl rfl, .inl rfl⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩, fun h _ _ => absurd rfl h⟩
        · exact ⟨⟨0, 0, 0, 0, 0, bc, oc.toInt, 0⟩, ⟨⟨.null, .null, .ptr bc oc, rfl, .inl rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩, fun h _ _ => absurd rfl h⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨0, 0, bh, oh.toInt, 0, 0, 0, 0⟩, ⟨⟨.null, .ptr bh oh, .null, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self]), .inl rfl⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩, fun h _ _ => absurd rfl h⟩
        · exact ⟨⟨0, 0, bh, oh.toInt, 0, bc, oc.toInt, 0⟩, ⟨⟨.null, .ptr bh oh, .ptr bc oc, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self]), .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩, fun h _ _ => absurd rfl h⟩
    · rcases hhv with rfl | ⟨bh, oh, rfl⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨pb, po, 0, 0, 0, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, .null, rfl, .inr rfl, .inl rfl, .inl rfl⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩, fun _ h _ => absurd rfl h⟩
        · exact ⟨⟨pb, po, 0, 0, 0, bc, oc.toInt, 0⟩, ⟨⟨.ptr pb po, .null, .ptr bc oc, rfl, .inr rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩, fun _ h _ => absurd rfl h⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨pb, po, bh, oh.toInt, 0, 0, 0, 0⟩, ⟨⟨.ptr pb po, .ptr bh oh, .null, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self]), .inl rfl⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩, fun _ _ h => absurd rfl h⟩
        · have hctx := hpre'.1.resolve_left (by simp)
          obtain ⟨nh, hstrH⟩ := queryStr_of_cString he0 (hpre'.2.1.resolve_left (by simp))
          obtain ⟨nc, hstrC⟩ := queryStr_of_cString he0 (hpre'.2.2.resolve_left (by simp))
          exact ⟨⟨pb, po, bh, oh.toInt, nh, bc, oc.toInt, nc⟩,
            ⟨⟨.ptr pb po, .ptr bh oh, .ptr bc oc, rfl, .inr rfl,
              .inr (by rw [int64_ofInt_toInt_self]), .inr (by rw [int64_ofInt_toInt_self])⟩, he0k, he0p, he0sz, sep_emp_right.mpr rfl⟩,
            fun _ _ _ => ⟨fun blk hst => queryCtxOk_with_errnoSlot init hviewBuilt he0 he0sz he0k hst hctx, hstrH, hstrC⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_errno_adequacy init hRT hGlL hGlLS hGlP hG_ok he0 he0k
    (S := cookieErrnoSpec bBuiltin view.errnoBlock eblk0 prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [cookieErrnoSpec, pslP, strP, CTy.unqual])
    herrno htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, hSlot⟩, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  obtain ⟨eblk', rfl, hst'⟩ : ErrnoSlot view.errnoBlock eblk0 h' := sep_emp_right.mp hSlot
  have he4' : ErrnoGlobal4 view.errnoBlock m' :=
    ⟨eblk', hH'.block (PMem.single_self _ _), hst'.1, hst'.2.1, hst'.2.2.1⟩
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
  exact ⟨hos', he4', by simp [psl_is_cookie_domain_acceptable_contract],
    by simpa [psl_is_cookie_domain_acceptable_contract] using hframe⟩

end Libpsl.Proof.Psl
