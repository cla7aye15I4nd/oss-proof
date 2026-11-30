import Zlib.Proof.Deflate.Api.Prime.Prime1

/-!
# `deflatePrime` body VC, split of the rest (`Zlib.Proof.DeflateApiPrime2`)

`primeRestSeg_of` proves `PrimeRestSeg` from two narrower segments:
* `PrimeCopySeg` (segment (b)): the `if (s->pending_out != s->pending_buf) { … }` block, ending in
  `PrimeMid` (full `DeflateStateInv`, `pending_out == pending_buf`, `sym_next == 0`, effect within
  `dw.ownedList`);
* `PrimeTailSeg` (segments (c)/(d)): the `need` check, the `do … while (bits)` loop with the
  `_tr_flush_bits` call, and `return Z_OK`, from a `PrimeMid` state.
`deflatePrime_safe_of'` is the resulting `ContractSafe` lift.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem PrimeMutPost.trans {prog : Prog} {gEnv : Env} {m m1 m2 : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64}
    (h1 : PrimeMutPost prog gEnv m os (.ptr sb soff) m1) (h2 : PrimeMutPost prog gEnv m1 os (.ptr sb soff) m2) :
    PrimeMutPost prog gEnv m os (.ptr sb soff) m2 := by
  rcases h1 with hmu1 | ⟨sb1, so1, dw1, hp1, hdw1, hdw1', heff1, hslk1⟩
  · exact PrimeMutPost.pre_mu hmu1 h2
  · injection hp1 with e1 e2; subst e1 e2
    rcases h2 with hmu2 | ⟨sb2, so2, dw2, hp2, hdw2, hdw2', heff2, hslk2⟩
    · exact Or.inr ⟨_, _, dw1, rfl, hdw1, DeflateStateInv.congr_all hmu2.2 hdw1', heff1.post_ext hmu2.1 hmu2.2,
        fun hs => (hslk1 hs).congr_block (hmu2.2 _)⟩
    · injection hp2 with e1 e2; subst e1 e2
      have hst_eq : dw1.stBid = dw2.stBid := by
        have e := hdw1'.1.2.2.1.symm.trans hdw2.1.2.2.1
        injection e with e1; injection e1
      have := DeflateWitness.unique_of_alloc hst_eq hdw1'.1.toAllocInv hdw2.1.toAllocInv; subst this
      have ht := LocalEffect.trans heff1 heff2
      have hf : (fun b => False ∨ (False ∧ (m.blocks b).isSome = true)) = (fun _ : BlockId => False) :=
        funext fun b => by simp
      rw [hf] at ht
      refine Or.inr ⟨_, _, dw1, rfl, hdw1, hdw2', ht.mono (fun _ _ h => by simpa using h)
        (fun _ h => by simpa using h) ?_ ?_, fun hs => hslk2 (hslk1 hs)⟩
      · intro b hb; rcases hb with hb | hb | ⟨_, hb⟩
        · exact hb
        · exact hb
        · exact False.elim hb
      · intro b hb; rcases hb with ⟨hb, _⟩ | hb <;> exact hb

/-- State after the `pending_out` copy block. -/
def PrimeMid (prog : Prog) (gEnv : Env) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (m' : Mem) : Prop :=
  DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
  readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
  readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
  PrimeMutPost prog gEnv mc os (.ptr sb soff) m'

/-- Segment (b): the `pending_out` copy block. -/
def PrimeCopySeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annA : AnnStmt) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (bits value : BitVec IntKind.i32.bits),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    (∀ s1 : SymState, s1.regs = prRegs dw.stBid bits value (.ptr sb soff) → s1.stack = [] → s1.os = os →
      LibGlobalsOk prog gEnv m0 os0 s1.mem os → PrimeMid prog gEnv mc os sb soff dw s1.mem → K.normal s1) →
    vcStmtGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := prRegs dw.stBid bits value (.ptr sb soff), stack := [], mem := mc, os := os } annA

/-- Segments (c)/(d): `need` check, `do … while (bits)` loop with `_tr_flush_bits`, `return Z_OK`. -/
def PrimeTailSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annTl : List AnnStmt) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (bits value : BitVec IntKind.i32.bits),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    0 ≤ bits.toInt → bits.toInt ≤ 16 →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      PrimeMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := prRegs dw.stBid bits value (.ptr sb soff), stack := [], mem := mc, os := os } annTl

theorem primeRestSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (annA annB : AnnStmt) (annTl : List AnnStmt)
    (hc : PrimeCopySeg h userExt annA) (ht : PrimeTailSeg h userExt (annB :: annTl)) :
    PrimeRestSeg h userExt (annA :: annB :: annTl) := by
  intro K mc os sb soff dw bits value hlib hdw hsb hsn hb0 hb16 hret
  rw [vcStmtListGen_cons_mk]
  refine hc _ mc os sb soff dw bits value hlib hdw hsb hsn ?_
  rintro ⟨r, stk, mm, oo⟩ hr hstk hoo hlib' ⟨hdw', hpo', hsn', hmp⟩
  dsimp only at hr hstk hoo hlib' hdw' hpo' hsn' hmp ⊢
  subst r stk oo
  exact ht _ mm os sb soff dw bits value hlib' hdw' hsb hpo' hsn' hb0 hb16
    (fun r m' hl hp => hret r m' hl (PrimeMutPost.trans hmp hp))

/-- `ContractSafe` for `deflatePrime`, given the two remaining body segments. -/
theorem deflatePrime_safe_of' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsegs : ∃ (annA annB : AnnStmt) (annTl : List AnnStmt),
      AnnStmt.eraseList (annA :: annB :: annTl) = prRestC ∧
      PrimeCopySeg h userExt annA ∧ PrimeTailSeg h userExt (annB :: annTl)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract := by
  obtain ⟨annA, annB, annTl, her, hc, ht⟩ := hsegs
  exact deflatePrime_safe_of h (deflatePrimeVC_of h userExt
    ⟨annA, annB :: annTl, her, primeRestSeg_of h userExt annA annB annTl hc ht⟩)

end Zlib.Proof.DeflateApi
