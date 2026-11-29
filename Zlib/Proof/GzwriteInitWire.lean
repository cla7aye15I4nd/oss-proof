import Zlib.Proof.GzwriteInitVC3

/-! # `gz_init`: assembly of the proved segments (`Zlib.Proof.GzwriteInitWire`)

Proved: declarations, `state->in = malloc(state->want << 1)` (all `malloc` outcomes), the `state->in == NULL`
test.  Remaining, as named hypotheses on the state right after the `in` store:
* `GzInitInFailHyp`: the failure branch `{ gz_error(state, Z_MEM_ERROR, "out of memory"); return -1; }`;
* `GzInitAfterInHyp`: everything after the test (the non-direct `out` allocation and `deflateInit2`, the
  `next_in` / `size` / `avail_out` / `next_out` / `x.next` stores, `return 0`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Failure branch of the `in` allocation, from the state just after `state->in = NULL`. -/
def GzInitInFailHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness), GzInitPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    ∀ n m' os' m'', MallocPost m os [.int .u64 n] .null m' os' →
      Sem.writeVal m' gw.gzBid gzwOffIn (CTy.int IntKind.u8).ptr .null = some m'' →
      ∀ kk : ContPost,
        kk.onReturn = (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_init (FrozenGzInitPost prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0]) 1).onReturn →
        vcStmtGen true prog zlibPointerConfig specs.toContracts gEnv (.int .i32) kk
          { regs := gzInitRegs gw.gzBid, stack := [], mem := m'', os := os' } gzInitInFail

/-- Everything after a successful `in` allocation. -/
def GzInitAfterInHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness), GzInitPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    ∀ n bid m' os' m'', MallocPost m os [.int .u64 n] (.ptr bid 0) m' os' →
      (∀ want, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "want" = some want → n.toNat = 2 * want) →
      Sem.writeVal m' gw.gzBid gzwOffIn (CTy.int IntKind.u8).ptr (.ptr bid 0) = some m'' →
      vcStmtListGen true prog zlibPointerConfig specs.toContracts gEnv (.int .i32)
        (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_init (FrozenGzInitPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
        { regs := gzInitRegs gw.gzBid, stack := [], mem := m'', os := os' } (gzInitBodyList.drop 4)

theorem gzw_want_bounds {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {w : Nat}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hw : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "want" = some w) : 8 ≤ w ∧ w < 2 ^ 31 := by
  rcases hinv with ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, _⟩
  rw [hw] at f4; cases f4; exact ⟨b3, b4⟩

theorem malloc_n_twice {want : Nat} (hw : want < 2 ^ 31) {bv : BitVec 32}
    (hbv : bv.toNat = 2 * (BitVec.ofNat IntKind.u32.bits want).toNat % 2 ^ 32) :
    (BitVec.ofInt 64 (bv.toNat : Int)).toNat = 2 * want := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have := bv.isLt
  have h2 : (BitVec.ofNat IntKind.u32.bits want).toNat = want := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by show want < 2 ^ 32; omega)
  rw [h2] at hbv
  omega

theorem gzInitBodyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (HF : GzInitInFailHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D))
    (HA : GzInitAfterInHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D)) :
    GzInitBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D) := by
  intro m os gw hp
  have hp0 := hp
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  have hbid : gw.gzBid = gw'.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, want, _, _, _, _, _, _, _, _, _,
    _, _, _, f4, _⟩
  rw [← hbid] at hgz_blk hpath_f f4
  have hok_g := gzStateLayoutOK_of_init h
  have hsat := (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "want" = some _)
    (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f4).2
  obtain ⟨gzb, hgzb, _⟩ := hgz_blk
  unfold GzInitRestVC
  refine gzInit_malloc_in h (c := (mallocSpec h.prog_fns_malloc fun _ _ _ _ => by
      simp [zlibExt, isStdLibcSym, stdLibcProtos]).toCallContract)
    rfl rfl rfl rfl rfl (fun n => ⟨n, rfl⟩) rfl hsat (by vc_field_vals_tac) ?_ ?_
  · intro n rv m' os' hpo
    have hgz' : m'.blocks gw.gzBid = m.blocks gw.gzBid := by
      rcases hpo.2.2 with ⟨_, hall⟩ | ⟨_, bid, _, _, _, _, _, _, hnone, _, _, _, _, _, _, hoth⟩
      · exact hall _
      · exact hoth _ (fun e => by rw [e, hnone] at hgzb; cases hgzb)
    have hsat' := hsat.of_blocks_eq hgz'
    have hvst : ValScalarTyped (CTy.int IntKind.u8).ptr rv := by
      rcases hpo.2.2 with ⟨rfl, _⟩ | ⟨_, bid, _, _, rfl, _⟩
      · exact vst_null
      · exact vst_ptr _ _
    obtain ⟨m'', hw, _, _⟩ := hsat'.writeField_some (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      rfl hvst
    exact ⟨gzb, hgz'.trans hgzb, m'', hw⟩
  · intro bv hbv rv m' os' m'' hpo hw
    have hgz' : m'.blocks gw.gzBid = m.blocks gw.gzBid := by
      rcases hpo.2.2 with ⟨_, hall⟩ | ⟨_, bid, _, _, _, _, _, _, hnone, _, _, _, _, _, _, hoth⟩
      · exact hall _
      · exact hoth _ (fun e => by rw [e, hnone] at hgzb; cases hgzb)
    have hsat' := hsat.of_blocks_eq hgz'
    have hvi : rv = .null ∨ ∃ b, rv = .ptr b 0 := by
      rcases hpo.2.2 with ⟨rfl, _⟩ | ⟨_, bid, _, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨bid, rfl⟩
    have hvst : ValScalarTyped (CTy.int IntKind.u8).ptr rv := by
      rcases hvi with rfl | ⟨b, rfl⟩
      · exact vst_null
      · exact vst_ptr _ _
    obtain ⟨m3, hw3, hsat3, _⟩ := hsat'.writeField_some (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      rfl hvst
    have hm3 : m3 = m'' := Option.some.inj (hw3.symm.trans hw)
    subst hm3
    refine gzInit_in_test h hsat3 (by vc_field_vals_tac) hvi (fun hn kk hkk => ?_) (fun hn => ?_)
    · subst hn; exact HF m os gw hp0 _ m' os' m3 hpo hw kk hkk
    · rcases hvi with h0 | ⟨b, rfl⟩
      · exact absurd h0 hn
      · refine HA m os gw hp0 _ b m' os' m3 hpo (fun want' hw' => ?_) hw
        rw [f4] at hw'; cases hw'
        exact malloc_n_twice (gzw_want_bounds hstep.2.1 (by rw [← hbid]; exact f4)).2 hbv

/-- `gz_init` as the `gz_init` field of `FrozenGzwriteSpecs`, from the two remaining obligations. -/
noncomputable def gzInitSpecOfHyps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (HF : GzInitInFailHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D))
    (HA : GzInitAfterInHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0) :=
  gzInitSpecOfBody h userExt _ (gzInitBodyVC_of h userExt D HF HA)

end Zlib.Proof
