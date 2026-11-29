import Zlib.Proof.GzreadPubGets9

/-! # `gzgets`: the do-while loop skeleton (annotation, condition, exits) from one iteration
(`Zlib.Proof.GzreadPubGets10`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- Memory part of the loop invariant, relative to the loop-entry state `s0`: one read step of the handle
(witness `gw1` at `s0`) writing only the caller buffer `b`. -/
def GzrpGInvM (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s : SymState) (gz b : BlockId)
    (o : Int64) (bv : BitVec 32) : Prop :=
  ∃ gw1 gw2, GzReadStepPre prog gEnv m0 os0 s0.mem s0.os gw1 ∧ gw1.gzBid = gz ∧
    FrozenGzReadStepPost prog gEnv m0 os0 s0.mem s0.os gw1 (fun x => x = b) s.mem s.os gw2 ∧
    GzStateInv prog.tags gEnv s.mem gw2 ∧
    (∀ rb, s0.os.readBudget = some rb → ∃ rb', s.os.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (s0.os.readBudget.isSome = true → s.os.readBudget.isSome = true) ∧
    (∃ blk, s.mem.blocks b = some blk ∧ blk.perm = .rw ∧ o.toInt.toNat + bv.toInt.toNat ≤ blk.size) ∧
    readIntField? prog.tags s.mem (.ptr gz 0) "gz_state" "skip" = some 0 ∧ s.stack = []

/-- The `gzgets` state `s` with `j` bytes copied (`buf = str + j`, `left = len - 1 - j`), relative to the
loop-entry state `s0`. -/
def GzrpGAtP (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s : SymState) (gz b : BlockId)
    (o : Int64) (bv : BitVec 32) (j : Nat) (eolV nV : Val) : Prop :=
  s0.regs = gzrpGRegs5 gz b o bv (bv.toInt.toNat - 1) ∧
    s.regs = gzrpGRegsF gz b o bv eolV nV (.int .u32 (BitVec.ofNat 32 (bv.toInt.toNat - 1 - j)))
      (Int64.ofNat (o.toInt.toNat + j)) ∧
    j ≤ bv.toInt.toNat - 1 ∧ 0 ≤ o.toInt ∧ 2 ≤ bv.toInt ∧ GzrpGInvM prog gEnv m0 os0 s0 s gz b o bv

/-- Loop invariant: a `GzrpGAtP` state with bytes left (`j < len - 1`); the counter is `left`. -/
def gzrpGInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (s0 : SymState) (n : Nat)
    (s : SymState) : Prop :=
  ∃ gz b o bv j eolV nV, GzrpGAtP prog gEnv m0 os0 s0 s gz b o bv j eolV nV ∧ j < bv.toInt.toNat - 1 ∧
    (strict = true → n = bv.toInt.toNat - 1 - j)

/-- Measure: the value of `left`. -/
def gzrpGMeas (s : SymState) : Nat :=
  match s.regs with
  | _ :: _ :: _ :: _ :: (_, .int _ v, _) :: _ => v.toNat
  | _ => 0

def gzrpGLA (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) : LoopAnn :=
  ⟨gzrpGInv prog gEnv m0 os0 strict, gzrpGMeas⟩

/-- The loop body. -/
def gzrpGBody (LA : LoopAnn) : AnnStmt :=
  match gzrpGLoop LA with
  | .doWhileLoop body _ _ _ => body
  | _ => .block []

/-- The loop-entry state. -/
abbrev gzrpGS0 (gz b : BlockId) (o : Int64) (bv : BitVec 32) (m1 : Mem) (os1 : OSState) : SymState :=
  { regs := gzrpGRegs5 gz b o bv (bv.toInt.toNat - 1), stack := [], mem := m1, os := os1 }

/-- The `gzgets` state with `j` bytes copied. -/
abbrev gzrpGSt (gz b : BlockId) (o : Int64) (bv : BitVec 32) (eolV nV : Val) (j : Nat) (stk : Env) (mm : Mem)
    (oss : OSState) : SymState :=
  { regs := gzrpGRegsF gz b o bv eolV nV (.int .u32 (BitVec.ofNat 32 (bv.toInt.toNat - 1 - j)))
      (Int64.ofNat (o.toInt.toNat + j)), stack := stk, mem := mm, os := oss }

/-- Named: one iteration of the loop body from a state with `j < len - 1` bytes copied: it completes with more
bytes copied and `eol` null or a pointer, or breaks with the bytes copied so far. -/
def GzrpGetsIterHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (b : BlockId) (o : Int64) (bv : BitVec 32) (K : ContPost)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) (s : SymState) (j : Nat) (eolV nV : Val),
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    GzrpGetsBuf m os gw b o bv →
    (strict = true → os1.readBudget.isSome = true) →
    K.onReturn = (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv]).onReturn →
    GzrpGAtP prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) s gw.gzBid b o bv j eolV nV →
    j < bv.toInt.toNat - 1 →
    (∀ s' j' eolV' nV', j < j' → (eolV' = .null ∨ ∃ eb eo, eolV' = .ptr eb eo) →
      GzrpGAtP prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) s' gw.gzBid b o bv j' eolV' nV' → K.normal s' ∧ K.onContinue s') →
    (∀ s' j' eolV' nV',
      GzrpGAtP prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) s' gw.gzBid b o bv j' eolV' nV' → K.onBreak s') →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr K s
      (gzrpGBody (gzrpGLA prog gEnv m0 os0 strict))

/-- A `GzrpGAtP` state is a `GzrpGetsMid` state (relative to the function entry). -/
theorem gzrp_gets_mid_of_at {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {b : BlockId}
    {o : Int64} {bv : BitVec 32} {s : SymState} {j : Nat} {eolV nV : Val}
    (hgw : GzStateInv prog.tags gEnv m gw) (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hbf : GzrpGetsBuf m os gw b o bv)
    (hA : GzrpGAtP prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) s gw.gzBid b o bv j eolV nV) :
    ∃ gw2, GzrpGetsMid prog gEnv m0 os0 m os gw b o bv s.mem s.os gw2 j := by
  obtain ⟨_, _, hj, ho0, h2, gw1', gw2, S1', hg1', F, hinv2, hb1, hb2, ⟨blk, hb, hrw, hsz⟩, _, _⟩ := hA
  have e : gw1' = gw1 := GzStateInvBase.gzr_witness_unique S1'.2.1 St.2.2.1 (hg1'.trans St.2.2.2.1.symm) S1'.2.2.1
  subst e
  obtain ⟨_, hW, _, _⟩ := hbf
  obtain ⟨b', o', bm, he, hbm, hbmrw, _⟩ := hW
  injection he with e1 _
  subst e1
  have hown : ∀ x ∈ gw.ownedList, (m.blocks x).isSome = true := fun x hx => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap x hx; rw [h1]; rfl
  obtain ⟨_, F0, _, hg, hb01, hb02⟩ := St
  refine ⟨gw2, ⟨gzrd_stepPre_of_post F.1,
    gzrd_frozenStep_mono (fun x hx => hx.elim False.elim (fun h => by subst h; exact ⟨rfl, bm, hbm, hbmrw⟩))
      (gzrd_frozenStep_trans hown F0 F), hinv2, F.1.2.2.1.trans hg, fun rb hrb => ?_, fun h => hb2 (hb02 h)⟩,
    by omega, ho0, blk, hb, hrw, hsz⟩
  obtain ⟨rb1, e1, e2⟩ := hb01 rb hrb
  obtain ⟨rb2, e3, e4⟩ := hb1 rb1 e1
  exact ⟨rb2, e3, Nat.le_trans e4 e2⟩

theorem gzrp_gets_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv}
    (HI : GzrpGetsIterHyp prog gEnv m0 os0 strict contracts) :
    GzrpGetsLoopHyp prog gEnv m0 os0 strict contracts (gzrpGLA prog gEnv m0 os0 strict) := by
  intro m os gw b o bv K m1 os1 gw1 hgw hmode St hbf h2 hbud hk hsk HX
  have Mid0 := gzrp_gets_mid0 St hbf
  have HI' := HI m os gw b o bv
  unfold gzrpGBody gzrpGLoop gzrpGetsTail at HI'
  unfold gzrpGLoop gzrpGetsTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HI' ⊢
  simp only [List.drop] at HI' ⊢
  rw [vcStmtGen_doWhileLoop_mk]
  dsimp only [gzrpGLA]
  have ho0 := Mid0.2.2.1
  have hL32 : bv.toInt.toNat - 1 < 2 ^ 32 := by have := BitVec.toInt_lt (x := bv); omega
  have hAt0 : GzrpGAtP prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) (gzrpGS0 gw.gzBid b o bv m1 os1)
      gw.gzBid b o bv 0 .undef .undef := by
    refine ⟨rfl, ?_, by omega, ho0, h2, gw1, gw1, St.1, St.2.2.2.1,
      gzrd_frozenStep_mono (fun _ h => h.elim) (Zlib.Proof.Gzread.gzr_frozenStepPost_refl St.1), St.2.2.1,
      fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Mid0.2.2.2, hsk, rfl⟩
    show gzrpGRegs5 gw.gzBid b o bv (bv.toInt.toNat - 1) = _
    rw [Nat.sub_zero, Nat.add_zero, gzrp_i64_ofNat_toNat ho0]
  have hmeas0 : gzrpGMeas (gzrpGS0 gw.gzBid b o bv m1 os1) = bv.toInt.toNat - 1 := by
    show (BitVec.ofNat 32 (bv.toInt.toNat - 1)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL32]
  refine ⟨?_, fun n s1 hI => ?_⟩
  · split
    · exact ⟨_, _, _, _, 0, _, _, hAt0, by omega, fun _ => by rw [hmeas0, Nat.sub_zero]⟩
    · exact ⟨_, _, _, _, 0, _, _, hAt0, by omega, fun h => by simp_all⟩
  obtain ⟨gz', b', o', bv', j, eolV, nV, hAt, hjL, hn⟩ : ∃ gz' b' o' bv' j eolV nV,
      GzrpGAtP prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) s1 gz' b' o' bv' j eolV nV ∧
        j < bv'.toInt.toNat - 1 ∧ (strict = true → n = bv'.toInt.toNat - 1 - j) := by
    split at hI
    · exact hI
    · obtain ⟨rfl, hI⟩ := hI
      obtain ⟨gz', b', o', bv', j, eolV, nV, hAt, hjL, _⟩ := hI
      exact ⟨gz', b', o', bv', j, eolV, nV, hAt, hjL, fun h => by simp_all⟩
  have hr := hAt.1
  simp only [gzrpGRegs5, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq, true_and, and_true] at hr
  obtain ⟨e1, ⟨e2, e3⟩, _, e5, _⟩ := hr
  subst e1; subst e2; subst e3; cases e5
  have exitK : ∀ (s' : SymState) j' e' n', GzrpGAtP prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) s'
      gw.gzBid b o bv j' e' n' → K.normal s' := fun s' j' e' n' hA' => by
    obtain ⟨gw2, hM⟩ := gzrp_gets_mid_of_at hgw St hbf hA'
    rcases s' with ⟨r', stk', mm, oss⟩
    have hrg := hA'.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, hskA, hstk⟩ := hA'.2.2.2.2.2
    dsimp only at hrg hstk hskA
    subst hrg; subst hstk
    exact HX mm oss gw2 j' e' n' _ hM hskA
  refine HI' _ m1 os1 gw1 s1 j eolV nV hgw hmode St hbf hbud hk hAt hjL (fun s' j' e' n' hjj he hA' => ?_)
    (fun s' j' e' n' hA' => exitK s' j' e' n' hA')
  have key : ∀ (X : Prop), X → X ∧ X := fun _ h => ⟨h, h⟩
  apply key
  dsimp only
  have hjL' := hA'.2.2.1
  rcases s' with ⟨r', stk', mm, oss⟩
  have hrg := hA'.2.1
  dsimp only at hrg
  subst hrg
  rw [vcExprR_logAnd_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  have hexit : K.normal (gzrpGSt gw.gzBid b o bv e' n' j' stk' mm oss) := exitK _ j' e' n' hA'
  by_cases hz : bv.toInt.toNat - 1 - j' = 0
  · exact vcBranch_int_eq_zero (by rw [hz]; rfl) (vcBranch_int_eq_zero rfl hexit)
  · have hnz : BitVec.ofNat 32 (bv.toInt.toNat - 1 - j') ≠ 0 := by
      intro he; apply hz
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    refine vcBranch_int_ne_zero hnz ?_
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, vcVarCont_some, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
      true_and]
    have hne : e' ≠ .undef := by rcases he with rfl | ⟨_, _, rfl⟩ <;> exact fun h => Val.noConfusion h
    refine ⟨hne, ?_⟩
    rw [vcExprR_lit_mk]
    rcases he with rfl | ⟨eb, eo, rfl⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_))
      have hm3 : gzrpGMeas (gzrpGSt gw.gzBid b o bv Val.null n' j' stk' mm oss) = bv.toInt.toNat - 1 - j' := by
        show (BitVec.ofNat 32 (bv.toInt.toNat - 1 - j')).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hInv : ∀ n0, (strict = true → n0 = bv.toInt.toNat - 1 - j') →
          gzrpGInv prog gEnv m0 os0 strict (gzrpGS0 gw.gzBid b o bv m1 os1) n0
            (gzrpGSt gw.gzBid b o bv Val.null n' j' stk' mm oss) :=
        fun n0 hn0 => ⟨_, _, _, _, j', _, _, hA', by omega, hn0⟩
      split
      · rename_i hs
        refine ⟨?_, hInv _ (fun _ => hm3)⟩
        rw [hm3, hn hs]; omega
      · rename_i hns; exact hInv 0 (fun hs => absurd hs hns)
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl hexit))

/-- **`H_gzgets`** from the inflate bundle and one iteration of the loop body (`HIS` / `HIT`, both modes). -/
theorem gzrp_gzgets_safeI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (HIS : GzrpGetsIterHyp prog gEnv m0 os0 false (gzrpGetsSpecs h userExt hi).toContracts)
    (HIT : GzrpGetsIterHyp prog gEnv m0 os0 true (gzrpGetsSpecs h userExt hi).toTermSpecs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract :=
  gzrp_gzgets_safeL h hi (gzrpGLA prog gEnv m0 os0 false) (gzrpGLA prog gEnv m0 os0 true)
    (gzrp_gets_loop HIS) (gzrp_gets_loop HIT)

end Zlib.Proof.GzreadPub
