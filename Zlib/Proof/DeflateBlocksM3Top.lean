import Zlib.Proof.DeflateBlocksM1Top
import Zlib.Proof.DeflateBlocksFastInsGlue2
import Zlib.Proof.DeflateBlocksFrozenTop
import Zlib.Proof.DeflateBlocksK3Top

/-! # Block functions with the Phase-2 `block_done` clause (`Zlib.Proof.DeflateBlocksM3Top`)

Post of every block function: the frozen `dbN1_FrozenBlockPostOld` plus
`ret = 1 (block_done) → flush ≠ Z_NO_FLUSH ∧ flush ≠ Z_FINISH`. The chain post
`dbA1_FrozenBlockPostO` now carries `dbM3_X` (the `≠ 4` half); the `≠ 0` half is the frozen `hr1`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- The block post with the `block_done` clause. -/
def dbM3_BlockPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  dbN1_FrozenBlockPostOld prog gEnv m0 os0 m os args ret m' os' ∧
  (∀ (sp : Val) (flush : BitVec IntKind.i32.bits), args = [sp, .int .i32 flush] →
    ret = .int .u32 1 → flush.toInt ≠ 0 ∧ flush.toInt ≠ 4) ∧
  ∀ (stBid : BlockId) (flush : BitVec IntKind.i32.bits), args = [.ptr stBid 0, .int .i32 flush] →
    ∀ r : BitVec IntKind.u32.bits, ret = .int .u32 r → (r.toInt = 2 ∨ r.toInt = 3) →
      dbN2_Fin prog.tags m' stBid

theorem dbM3_post_of_O {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m' os') :
    dbM3_BlockPost prog gEnv m0 os0 m os args rv m' os' := by
  obtain ⟨hF, hx⟩ := hpo
  refine ⟨hF, fun sp fl ha hr => ⟨?_, (hx (Or.inl hr) sp fl ha).1 hr⟩, fun stB fl ha r hret hr23 => ?_⟩
  rotate_left
  · subst hret
    rcases hr23 with h | h
    · have e : r = 2 := BitVec.eq_of_toInt_eq (by rw [h]; decide)
      subst e
      exact (hx (Or.inr (Or.inl rfl)) _ fl ha).2 (by decide) stB rfl
    · have e : r = 3 := BitVec.eq_of_toInt_eq (by rw [h]; decide)
      subst e
      exact (hx (Or.inr (Or.inr rfl)) _ fl ha).2 (by decide) stB rfl
  rcases hF with ⟨⟨_, _, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, _, _, hret, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hr1, _⟩, _⟩
  rw [ha] at hargs
  have e := eq_of_heq (Val.int.inj (List.cons.inj (List.cons.inj hargs).2).1).2
  rw [hr] at hret
  have er := eq_of_heq (Val.int.inj hret).2
  subst e er
  exact hr1 (by decide)

theorem dbM3_O_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : dbM3_BlockPost prog gEnv m0 os0 m os args rv m' os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m' os' :=
  by
  refine ⟨hpo.1, fun hr sp fl ha => ⟨fun h1 => (hpo.2.1 sp fl ha h1).2, fun hne stB hsp => ?_⟩⟩
  subst hsp
  rcases hr with h | h | h
  · exact absurd h hne
  · exact hpo.2.2 stB fl ha 2 h (Or.inl (by decide))
  · exact hpo.2.2 stB fl ha 3 h (Or.inr (by decide))

/-- Retype a frozen call spec along a post equivalence. -/
noncomputable def dbM3_convPost {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop} {Post1 Post2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (f : FrozenCallSpec prog cfg ext fn Pre Post1)
    (h12 : ∀ m os args rv m' os', Post1 m os args rv m' os' → Post2 m os args rv m' os')
    (h21 : ∀ m os args rv m' os', Post2 m os args rv m' os' → Post1 m os args rv m' os') :
    FrozenCallSpec prog cfg ext fn Pre Post2 :=
  dbA1_FrozenCallSpec_convert f (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hpo => h12 _ _ _ _ _ _ hpo)
    (fun {mc m os args bs} hs hp => by
      have hm := f.spec.pre_mono (m_clean := mc) (m := m) (os := os) (args := args) bs hs.next_le hs.abs_clean hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq] at hm; exact hm hp)
    (fun {mc m m' os os' args rv bs} hs hp hpo => by
      have hm := f.spec.post_stack (m_clean := mc) (m := m) (m' := m') (os := os) (os' := os') (args := args)
        (rv := rv) bs hs.next_le hs.abs_clean hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq, f.post_eq] at hm; exact hm hp (h21 _ _ _ _ _ _ hpo))
    (fun {mc m ma os os' args rv bs} hs hp hpo => by
      have hm := f.spec.post_drop (m_clean := mc) (m := m) (m_after := ma) (os := os) (os' := os') (args := args)
        (rv := rv) bs hs.next_le hs.abs_clean hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq, f.post_eq] at hm; exact h12 _ _ _ _ _ _ (hm hp (h21 _ _ _ _ _ _ hpo)))

noncomputable def dbM3_ofO {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    (f : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn Pre (dbA1_FrozenBlockPostO prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn Pre (dbM3_BlockPost prog gEnv m0 os0) :=
  dbM3_convPost f (fun _ _ _ _ _ _ h => dbM3_post_of_O h) (fun _ _ _ _ _ _ h => dbM3_O_of_post h)

/-- `deflate_huff`: frozen pre, post with the `block_done` clause; closed. -/
noncomputable def dbM3_deflateHuffSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (dbN1_FastPreOld prog gEnv m0 os0) (dbM3_BlockPost prog gEnv m0 os0) :=
  dbM3_ofO (dbD1_deflateHuffSpec h userExt)

/-- `deflate_rle`: frozen pre, post with the `block_done` clause; closed. -/
noncomputable def dbM3_deflateRleSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (dbN1_FastPreOld prog gEnv m0 os0) (dbM3_BlockPost prog gEnv m0 os0) :=
  dbM3_ofO (dbD1_deflateRleSpec h userExt)

/-- `deflate_fast`: frozen pre, post with the `block_done` clause (open: `hLmEff`, `hM11`). -/
noncomputable def dbM3_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (dbN1_FastPreOld prog gEnv m0 os0) (dbM3_BlockPost prog gEnv m0 os0) :=
  dbM3_ofO (dbE2_deflateFastSpec0 h userExt dbA2_fastPrevLen_holds hLmEff hM11)

/-- `deflate_slow`: frozen pre, post with the `block_done` clause (open as in `dbM1_deflateSlowSpec`). -/
noncomputable def dbM3_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hEntry : dbK2_LoopEntryObl prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbN1_LevelPosPreOld prog gEnv m0 os0) (dbM3_BlockPost prog gEnv m0 os0) :=
  dbM3_ofO (dbM1_deflateSlowSpec h userExt hLmEff hDist hEntry hFl hMa hLv)

end Zlib.Proof
