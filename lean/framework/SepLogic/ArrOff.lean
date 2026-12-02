import SepLogic.Lit

/-!
# Pointers into Owned Byte Arrays, Lending, String Literals (`SepLogic.ArrOff`)

`SepLogic.Arr` accesses an owned array through a pointer to its first element. A function
that receives `out + outlen` writes through a pointer into the middle of the array. For
arrays of one-byte integers this file has the two rules that are needed: `p + i`
(`SafeN.oarr_ptr_add`) and `p[i]` as the target of an assignment (`SafeN.oarr_index_lval`),
both for `p = .ptr b (Int64.ofInt q)` with `q` an offset inside the array. The assignment
itself is `SafeN.arr_assign`, which is stated for any element.

`arr_farr` lends the initialised prefix of an owned array of scalars to a callee that only
reads it (`FArr` in the callee's frame).

`litStr b s` is the block of a string literal with its exact contents:
`SafeN.str_lit_own_litStr` keeps it as an atom instead of forgetting it, so that it can be
lent to a reader (`litStr_farr`); `St.forget_at` (`SepLogic.Lit`) drops it (or any other
atom) before the function returns. `SafeN.str_lit_own` of `SepLogic.Lit` is the rule for a
literal that is only indexed: it keeps the weaker atom `robytes`.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- Reading a scalar depends on the block, not on the identifier it is stored under. -/
theorem readVal_congr_blockId (tags : TypeEnv) {m1 m2 : Mem} {b1 b2 : BlockId}
    (hb : m1.blocks b1 = m2.blocks b2) (off : Int64) {ty : CTy} {sk : ScalarKind}
    (hsk : scalarKind? ty = some sk) :
    readVal tags m1 b1 off ty = readVal tags m2 b2 off ty := by
  unfold scalarKind? at hsk
  unfold readVal Mem.readBytes
  cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk <;> simp [hb]

unseal arr in
/-- The initialised prefix of an owned array of scalars is a readable buffer for anyone
whose frame contains what the owner owns. `atoms` is the owner's symbolic heap and `i` the
position of the array. -/
theorem arr_farr {tags : TypeEnv} {atoms : List HProp} {i : Nat} {kd : AllocKind} {b : BlockId}
    {el : CTy} {sk : ScalarKind} {len n : Nat} {vals : Nat → Option Val} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (arr tags kd b el len vals))
    (hsk : scalarKind? el = some sk) (hn : n ≤ len)
    (hinit : ∀ j, j < n → ∃ x, vals j = some x)
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk) :
    FArr tags F' b el n := by
  obtain ⟨h1, h2, _, rfl, ⟨blk, rfl, hsz, _, _, _, hval⟩, _⟩ := (sepList_nth hi).mp hl
  have hF : F' b = some blk :=
    hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  refine ⟨blk, hF, Nat.le_trans (Nat.mul_le_mul_right _ hn) hsz, ?_⟩
  intro j hj m b' hm
  obtain ⟨x, hx⟩ := hinit j hj
  refine ⟨x, ?_⟩
  rw [readVal_congr_blockId tags (m2 := memOfBlock b blk) (b2 := b)
    (hm.trans (memOfBlock_blocks b blk).symm) _ hsk]
  exact hval j x (by omega) hx _ (memOfBlock_blocks b blk)

/-- Replace an atom by a weaker description of the same heaplet. -/
theorem St.weaken_at {m : Mem} {A A' : HProp} {atoms : List HProp} {F : PMem} {i : Nat}
    (hS : St m atoms F) (hi : nth? atoms i = some A) (himp : ∀ h, A h → A' h) :
    St m (replaceAt atoms i A') F := by
  obtain ⟨h1, h2, hA, hrest, hd, hH⟩ := hS.focus hi
  exact St.of_replace hi (himp h1 hA) hrest hd hH

unseal arr in
/-- An owned array seen at an element type that differs only by qualifiers and typedef
names (`punycode_uint` and `unsigned`). -/
theorem arr_retype {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {el el' : CTy} {len : Nat}
    {vals : Nat → Option Val} {h : PMem} (hu : el'.unqual = el.unqual)
    (hs : arr tags kd b el len vals h) : arr tags kd b el' len vals h := by
  obtain ⟨blk, rfl, hsz, hperm, hkind, hba, hval⟩ := hs
  have hsE : sizeofTy tags el' = sizeofTy tags el := by
    rw [← sizeofTy_unqual, hu, sizeofTy_unqual]
  have haE : alignofTy tags el' = alignofTy tags el := by
    rw [← alignofTy_unqual, hu, alignofTy_unqual]
  refine ⟨blk, rfl, by rw [hsE]; exact hsz, hperm, hkind, by rw [haE]; exact hba, ?_⟩
  intro i x hi hx m hm
  rw [hsE, ← readVal_unqual, hu, readVal_unqual]
  exact hval i x hi hx m hm

/-- A readable buffer seen at an element type that differs only by qualifiers and typedef
names. -/
theorem FArr.retype {tags : TypeEnv} {F : PMem} {b : BlockId} {el el' : CTy} {len : Nat}
    (h : FArr tags F b el len) (hu : el'.unqual = el.unqual) : FArr tags F b el' len := by
  obtain ⟨blk, hF, hsz, hrd⟩ := h
  have hsE : sizeofTy tags el' = sizeofTy tags el := by
    rw [← sizeofTy_unqual, hu, sizeofTy_unqual]
  refine ⟨blk, hF, by rw [hsE]; exact hsz, ?_⟩
  intro i hi m b' hm
  obtain ⟨v, hv⟩ := hrd i hi m b' hm
  exact ⟨v, by rw [hsE, ← readVal_unqual, hu, readVal_unqual]; exact hv⟩

/-! ## String literals -/

/-- The block of the string literal `str`: its bytes and a terminator. -/
def litStr (b : BlockId) (str : String) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.size = str.utf8ByteSize + 1 ∧
    ∀ i, blk.bytes i = .byte ((str.toUTF8[i]?).getD 0)

/-- A string literal is a readable buffer of `char` (terminator included) for anyone whose
frame contains it. -/
theorem litStr_farr {tags : TypeEnv} {atoms : List HProp} {i : Nat} {b : BlockId} {str : String}
    {el : CTy} {k : IntKind} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (litStr b str)) (hby : ByteTy el k)
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk) :
    FArr tags F' b el (str.utf8ByteSize + 1) := by
  obtain ⟨h1, h2, _, rfl, ⟨blk, rfl, hsz, hbytes⟩, _⟩ := (sepList_nth hi).mp hl
  have hF : F' b = some blk :=
    hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  refine ⟨blk, hF, by rw [hby.sizeof, hsz]; omega, ?_⟩
  intro j hj m b' hm
  rw [hby.sizeof]
  obtain ⟨x, hrd, _⟩ := readVal_byte (tags := tags) (o := (j : Int)) hm hby (by omega)
    (by simp only [Int.toNat_natCast]; omega) (by simpa using hbytes j)
  exact ⟨_, by simpa using hrd⟩

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- A string literal allocates a read-only block, which is kept as the atom `litStr` (the
block is the next one of the memory before, and its bytes are those of the literal). -/
theorem SafeN.str_lit_own_litStr {n : Nat} {str : String} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hS : St m atoms F)
    (hk : ∀ m', St m' (litStr m.nextBlock str :: atoms) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr m.nextBlock 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          env blks m' os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.strLit str) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_strLit (str := str) rfl hsz ?_
  intro base bid m' halloc
  have h1 : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have h2 : m' = (m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).2 :=
    (congrArg Prod.snd halloc).symm
  subst h1 h2
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨hH', hd⟩ := hH.add_fresh (m.fresh _ (Nat.le_refl _))
    (fun x hx => alloc_blocks_ne m _ _ _ _ _ _ hsz (by decide) (Nat.mod_one _) hx)
    (alloc_blocks_eq m _ _ _ _ _ _ hsz (by decide) (Nat.mod_one _))
  exact hk _ (St.of_cons ⟨_, rfl, rfl, fun _ => rfl⟩ hl hd hH')

/-- `SafeN.index_frame` when the expression has already modified something (`a[i++] =
b[j]`): what was modified is owned, so it is not the array of the frame. -/
theorem SafeN.index_frame_mods {n : Nat} {iv : Val} {ity pty el : CTy} {b : BlockId} {blk : Block}
    {len : Nat} {kk : IntKind} {idx : Int} {sk : ScalarKind}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hF : F b = some blk) (harr : ArrBlk prog.tags el len blk)
    (hpty : pty.unqual = .ptr el)
    (hidx : valAsInt? iv = some (kk, idx))
    (hsk : scalarKind? el = some sk)
    (hmods : ModsOwned atoms mods)
    (hlo : 0 ≤ idx) (hhi : idx < len)
    (hk : ∀ v, Canon sk v →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval iv ity) (.indexIdxF .rval (.ptr b 0) pty :: fs)) ctx mods)
        env blks m os k) := by
  have hb := hS.frame_block hF
  have hsz : sizeofTy prog.tags el = sk.bytes := sizeofTy_scalar _ hsk
  have hpos := sk.bytes_pos
  have hmax : (max 1 (sizeofTy prog.tags el : Int) : Int) = (sizeofTy prog.tags el : Int) :=
    Int.max_eq_right (by omega)
  obtain ⟨v, hrd⟩ := harr.2 idx.toNat (by omega) m b hb
  have hcast : ((idx.toNat : Nat) : Int) = idx := Int.toNat_of_nonneg hlo
  rw [hcast] at hrd
  have hle : idx * (sizeofTy prog.tags el : Int) ≤ blk.size := by
    have h1 : idx.toNat * sizeofTy prog.tags el ≤ len * sizeofTy prog.tags el :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : ((idx.toNat * sizeofTy prog.tags el : Nat) : Int) ≤ (blk.size : Int) :=
      Int.ofNat_le.mpr (Nat.le_trans h1 harr.1)
    rw [Int.natCast_mul, hcast] at h2
    exact h2
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b 0) el idx =
      some (.ptr b (Int64.ofInt (idx * (sizeofTy prog.tags el : Int)))) := by
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := el) (idx := idx) hb
      (by rw [hmax]; exact Int.mul_nonneg hlo (Int.natCast_nonneg _)) (by rw [hmax]; exact hle)
    rw [hmax] at this
    exact this
  refine SafeN.of_exprPure ?_ (hk v (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hpty, hidx, hadd,
    readPlace_scalar hsk (hS.no_conflict_frame hF hmods _ _) hrd, bind, Option.bind]
  rfl

/-- `p + i` for `p` a pointer into an owned array of one-byte integers, or one past it. -/
theorem SafeN.oarr_ptr_add {n : Nat} {ity pty el ael : CTy} {b : BlockId} {kd : AllocKind}
    {len : Nat} {vals : Nat → Option Val} {kk ka k : IntKind} {bv : BitVec kk.bits} {q idx : Int}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b ael len vals))
    (hby : ByteTy ael ka) (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ q) (h1 : q ≤ len) (h2 : 0 ≤ q + idx) (h3 : q + idx ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (q + idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .add (.ptr b (Int64.ofInt q)) pty :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hsz⟩ := hS.arr_block hi
  have hlen : len ≤ blk.size := by rw [hby.sizeof] at hsz; omega
  exact SafeN.binop
    (applyBinary_bptr_add hb hpty (hel.sizeof _) hidx.valAsInt hlen h0 h1 h2 h3) hk

/-- `p[i]` as the target of an assignment, for `p` a pointer into an owned array of
one-byte integers: the place of element `q + idx`. -/
theorem SafeN.oarr_index_lval {n : Nat} {ity pty el ael : CTy} {b : BlockId} {kd : AllocKind}
    {len : Nat} {vals : Nat → Option Val} {k kk : IntKind} {bv : BitVec kk.bits}
    {q idx : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b ael len vals))
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = ael.unqual)
    (hby : ByteTy ael k) (hidx : IntOf kk bv idx)
    (hq0 : 0 ≤ q) (hq1 : q ≤ len) (h0 : 0 ≤ q + idx) (h1 : q + idx < len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((q + idx) * ((ScalarKind.int k).bytes : Int))) el) fs)
        ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .lval (.ptr b (Int64.ofInt q)) pty :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hsz⟩ := hS.arr_block hi
  have hlen : len ≤ blk.size := by rw [hby.sizeof] at hsz; omega
  have hbyE : ByteTy el k := hby.of_unqual hel
  have hadd := evalPtrAdd_bytes (cfg := cfg) (tags := prog.tags) (el := el) hb (hbyE.sizeof _) hlen
    hq0 hq1 h0 (by omega : q + idx ≤ len)
  have hone : ((ScalarKind.int k).bytes : Int) = 1 := by
    show ((k.bytes : Nat) : Int) = 1
    rw [hby.2]; rfl
  rw [hone, Int.mul_one] at hk
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hidx.valAsInt, hadd, readPlace, bind, Option.bind]
  rfl

end

set_option hygiene false in
/-- `p + i` for a pointer into an owned byte array of the symbolic heap, `p` at offset `q`
(pass `0` for a pointer to the first element): `c_oarr_add q`. Leaves nothing when the
bounds are linear arithmetic. -/
macro "c_oarr_add" q:term:max : tactic =>
  `(tactic| (apply SafeN.oarr_ptr_add (hS := hS) (q := $q)
             · c_nth
             · exact ⟨rfl, rfl⟩
             · rfl
             · exact ⟨rfl, rfl⟩
             · first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
             · c_side
             · c_side
             · c_side
             · c_side))

set_option hygiene false in
/-- `p[i]` as an assignment target, `p` at offset `q` of an owned byte array:
`c_oarr_lval q`. -/
macro "c_oarr_lval" q:term:max : tactic =>
  `(tactic| (apply SafeN.oarr_index_lval (hS := hS) (q := $q)
             · c_nth
             · rfl
             · rfl
             · exact ⟨rfl, rfl⟩
             · first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
             · c_side
             · c_side
             · c_side
             · c_side))

set_option hygiene false in
/-- `c_index_frame` when the expression has already modified owned objects:
`c_index_frame_mods hF harr`. Leaves the two bound checks. -/
macro "c_index_frame_mods" hF:term:max harr:term:max : tactic =>
  `(tactic| (apply SafeN.index_frame_mods (hS := hS) (hF := $hF) (harr := $harr)
             · rfl
             · rfl
             · rfl
             · repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned))))

set_option hygiene false in
/-- A string literal whose block is kept as the atom `litStr _ str` at the front of the
symbolic heap. -/
macro "c_str_lit" : tactic =>
  `(tactic| (apply SafeN.str_lit_own_litStr (hS := hS)
             · decide
             clear hS; intro _ hS))

end C99.Logic
