import SepLogic.CStr
import SepLogic.Arr

/-!
# Lending an Owned Array to a Reader (`SepLogic.Lend`)

A function that builds a string in a local array and passes it to a function that only
reads it (`char buf[16]; …; is_ip4(buf)`) owns the array, while the callee's contract
asks for a string in *its* frame (`FnSpec.ro`). The callee's frame is everything the
caller does not hand over, the caller's own atoms included, so the caller can establish
the read-only part of the contract from what it owns: `SafeN.call_lend_arr`.

`arr_cstr` is the fact that makes this useful for strings: an owned array of one-byte
integers whose elements up to a zero are initialised holds a NUL-terminated string.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- A memory that consists of one block. -/
def memOfBlock (b : BlockId) (blk : Block) : Mem where
  blocks := fun x => if x = b then some blk else none
  nextBlock := b + 1
  fresh := by
    intro x (hx : b + 1 ≤ x)
    have : x ≠ b := Nat.ne_of_gt hx
    simp [this]

theorem memOfBlock_blocks (b : BlockId) (blk : Block) : (memOfBlock b blk).blocks b = some blk := by
  simp [memOfBlock]

/-- What an initialised one-byte integer element says about the byte it occupies: the
byte is concrete, and it is zero exactly when the element is. -/
theorem byte_of_elem {tags : TypeEnv} {b : BlockId} {blk : Block} {el : CTy} {k : IntKind}
    {i : Nat} {x : BitVec k.bits} (hby : ByteTy el k) (hlt : i < blk.size)
    (hrd : ∀ m : Mem, m.blocks b = some blk →
      readVal tags m b (Int64.ofInt ((i : Int) * (sizeofTy tags el : Int))) el = some (.int k x)) :
    ∃ u : UInt8, blk.bytes i = .byte u ∧ (x.toNat = 0 ↔ u = 0) := by
  have hb := memOfBlock_blocks b blk
  have hrd' : readVal tags (memOfBlock b blk) b (Int64.ofInt (i : Int)) el = some (.int k x) := by
    have := hrd _ hb
    rw [hby.sizeof tags] at this
    simpa using this
  obtain ⟨u, hu⟩ := byte_of_readVal (o := (i : Int)) hb hby (by omega) (by simpa using hlt) hrd'
  obtain ⟨x', hx', hxz⟩ := readVal_byte (tags := tags) (o := (i : Int)) hb hby (by omega)
    (by simpa using hlt) hu
  rw [hrd'] at hx'
  cases hx'
  exact ⟨u, by simpa using hu, hxz⟩

/-- Among elements that are initialised up to a zero, there is a first zero. -/
theorem first_zero {k : IntKind} {vals : Nat → Option Val} :
    ∀ (j : Nat), (∀ i, i ≤ j → ∃ x : BitVec k.bits, vals i = some (.int k x)) →
      (∃ x : BitVec k.bits, vals j = some (.int k x) ∧ x.toNat = 0) →
      ∃ n, n ≤ j ∧ (∃ x : BitVec k.bits, vals n = some (.int k x) ∧ x.toNat = 0) ∧
        ∀ i, i < n → ∃ x : BitVec k.bits, vals i = some (.int k x) ∧ x.toNat ≠ 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hinit hz
    by_cases hex : ∃ i, i < j ∧ ∃ x : BitVec k.bits, vals i = some (.int k x) ∧ x.toNat = 0
    · obtain ⟨i, hij, hzi⟩ := hex
      obtain ⟨n, hn, hzn, hlt⟩ := ih i hij (fun i' hi' => hinit i' (by omega)) hzi
      exact ⟨n, by omega, hzn, hlt⟩
    · refine ⟨j, Nat.le_refl j, hz, ?_⟩
      intro i hi
      obtain ⟨x, hx⟩ := hinit i (by omega)
      exact ⟨x, hx, fun h0 => hex ⟨i, hi, x, hx, h0⟩⟩

/-- An owned array of one-byte integers whose first `n` elements are non-zero and whose
element `n` is zero holds a string of length `n`, for anyone whose frame contains what the
owner owns. `atoms` is the owner's symbolic heap and `i` the position of the array. -/
theorem arr_cstr {tags : TypeEnv} {atoms : List HProp} {i : Nat} {kd : AllocKind} {b : BlockId}
    {el : CTy} {k : IntKind} {len n : Nat} {vals : Nat → Option Val} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (arr tags kd b el len vals))
    (hby : ByteTy el k) (hn : n < len)
    (hz : ∃ x : BitVec k.bits, vals n = some (.int k x) ∧ x.toNat = 0)
    (hnz : ∀ j, j < n → ∃ x : BitVec k.bits, vals j = some (.int k x) ∧ x.toNat ≠ 0)
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk) :
    CStr tags F' b el 0 n := by
  obtain ⟨h1, h2, _, rfl, ⟨blk, rfl, hsz, _, _, _, hval⟩, _⟩ := (sepList_nth hi).mp hl
  have hF : F' b = some blk :=
    hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  rw [hby.sizeof tags] at hsz
  obtain ⟨x, hx, hx0⟩ := hz
  obtain ⟨u, hu, hxu⟩ := byte_of_elem (tags := tags) (b := b) hby (by omega : n < blk.size)
    (fun m hm => hval n _ hn hx m hm)
  have hu0 : u = 0 := hxu.mp hx0
  subst hu0
  refine CStr.of_block hF hby (Int.le_refl 0) ⟨?_, ?_, ?_⟩ (fun j hj => absurd hj (by simp))
  · simp only [Int.toNat_zero, Nat.zero_add]; omega
  · intro j hj
    obtain ⟨xj, hxj, hxj0⟩ := hnz j hj
    obtain ⟨uj, huj, hxuj⟩ := byte_of_elem (tags := tags) (b := b) hby (by omega : j < blk.size)
      (fun m hm => hval j _ (by omega) hxj m hm)
    exact ⟨uj, by simpa using huj, fun h0 => hxj0 (hxuj.mpr h0)⟩
  · simpa using hu

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- **Call that lends what the caller owns, read-only.** The precondition owns nothing;
the read-only part of the callee's contract is established for any frame `F'` that
contains the caller's frame and everything the caller owns (`h2`, a heaplet satisfying
the caller's atoms). The atoms come back untouched.

`SafeN.call_lend` (`SepLogic.Flow`) is the rule that also hands atoms over and states the
read-only part for the frame `PMem.union h2 F`; this one hands nothing over and states it
for any frame that contains what the caller owns, which is the form `arr_cstr` takes. -/
theorem SafeN.call_lend_arr {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hpre : S.pre g args PMem.empty)
    (hro : ∀ h2 F', sepList atoms h2 → (∀ b blk, h2 b = some blk → F' b = some blk) →
      PMem.Sub F F' → S.ro g args F')
    (hk : ∀ rv m' os', St m' (S.post g args rv :: atoms) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call g hd hΓ hsig hco hS hG
    (fun h hl => ⟨PMem.empty, h, PMem.disj_empty_left h, rfl, hpre, hl⟩)
    (fun h2 hl2 hd => hro h2 (PMem.union h2 F) hl2
      (fun _ _ hb => PMem.union_some.mpr (.inl hb)) ((PMem.Sub.refl F).union_right hd)) hk

end

end C99.Logic
