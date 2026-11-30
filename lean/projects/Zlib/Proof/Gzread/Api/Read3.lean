import Zlib.Proof.Gzread.Api.Read1
import Zlib.Proof.Gzread.Api.Read2

/-! # `gzread` tail: `if ((int)len < 0) …; len = (unsigned)gz_read(state, buf, len);` (`Zlib.Proof.GzreadApiRead3`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

/-- The `gzread` state after read steps from the entry `(m, os, gw)` whose extra writes lie in `X`. -/
def GzraRdSt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (X : BlockSet) (m : Mem) (os : OSState)
    (gw : GzWitness) (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 ∧ FrozenGzReadStepPost prog gEnv m0 os0 m os gw X m1 os1 gw1 ∧
    GzStateInv prog.tags gEnv m1 gw1 ∧ gw1.gzBid = gw.gzBid ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os1.readBudget.isSome = true)

theorem gzra_rdSt_of_USt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {X : BlockSet}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1) : GzraRdSt prog gEnv m0 os0 X m os gw m1 os1 gw1 :=
  ⟨St.1, gzrd_frozenStep_mono (fun _ h => h.elim) St.2.1, St.2.2.1, St.2.2.2.1, St.2.2.2.2.1, St.2.2.2.2.2⟩

/-- `GzraRdSt` with the read-side rest clause carried from the entry. -/
def GzraRdStR (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (X : BlockSet) (m : Mem) (os : OSState)
    (gw : GzWitness) (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 ∧ FrozenGzReadStepPost prog gEnv m0 os0 m os gw X m1 os1 gw1 ∧
    GzStateInv prog.tags gEnv m1 gw1 ∧ gw1.gzBid = gw.gzBid ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os1.readBudget.isSome = true) ∧
    (GzReadRest prog.tags m gw.gzBid → GzReadRest prog.tags m1 gw.gzBid)

theorem gzra_rdStR_of_USt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {X : BlockSet}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hR : GzReadRest prog.tags m gw.gzBid → GzReadRest prog.tags m1 gw.gzBid) :
    GzraRdStR prog gEnv m0 os0 X m os gw m1 os1 gw1 :=
  ⟨St.1, gzrd_frozenStep_mono (fun _ h => h.elim) St.2.1, St.2.2.1, St.2.2.2.1, St.2.2.2.2.1, St.2.2.2.2.2, hR⟩

theorem gzra_rdSt_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {bi : Nat}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {args : List Val}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hargs : args[0]? = some (.ptr gw.gzBid 0))
    (St : GzraRdStR prog gEnv m0 os0 (gzraBufSet m args bi) m os gw m1 os1 gw1) (r : BitVec 32) :
    GzraPostWR gzraRetI32W 0 bi prog gEnv m0 os0 m os args (.int .i32 r) m1 os1 := by
  obtain ⟨_, F, hinv1, _, hb1, hb2, hR⟩ := St
  refine ⟨⟨⟨r, rfl⟩, hb1, hb2, Or.inr ⟨gw.gzBid, hargs, hmode, fun gwX hgX hiX _ => ?_⟩⟩, fun gb hg hr => ?_⟩
  · have e := GzStateInvBase.gzr_witness_unique hgw hiX hgX.symm hmode
    subst e
    exact ⟨gw1, F, hinv1⟩
  · rw [hargs] at hg; cases hg; exact hR hr

theorem gzra_toInt_nonneg {x : BitVec 32} (h : ¬ (BitVec.ofInt 32 (x.toNat : Int)).toInt < 0) :
    x.toNat < 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toInt_ofInt] at h
  have he : ((x.toNat : Int) % ((2 ^ 32 : Nat) : Int)) = x.toNat := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [Int.bmod] at h
  rw [he] at h
  have e : (((2 ^ 32 : Nat)) : Int) = 4294967296 := rfl
  rw [e] at h
  split at h <;> omega

theorem gzra_vcBinary_i32_lt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .lt a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
  exact ⟨trivial, hk⟩

/-- The `(int)len < 0` exit block of `gzread`. -/
def gzraReadLenErrBlock : AnnStmt :=
  match gzraReadRest with
  | .ifStmt _ t _ :: _ => t
  | _ => .block []

/-- Statements of `gzread` after `len = (unsigned)gz_read(state, buf, len);`. -/
def gzraReadZeroTail : List AnnStmt := gzraReadRest.drop 2

/-- Named continuation: the `(int)len < 0` block, from a reached state. -/
def GzraReadLenErrHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (buf : Val) (len : BitVec 32) (gw : GzWitness) (k : ContPost) (m1 : Mem)
    (gw1 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os gw1 →
    (GzReadRest prog.tags m gw.gzBid → GzReadRest prog.tags m1 gw.gzBid) →
    (strict = true → os.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzread (GzraPostWR gzraRetI32W 0 1 prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, buf, .int .u32 len]).onReturn →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len, stack := [], mem := m1, os := os }
      gzraReadLenErrBlock

/-- Named continuation: `if (len == 0) { … } return (int)len;` after `gz_read`. -/
def GzraReadZeroHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (buf : Val) (len : BitVec 32) (gw : GzWitness) (k : ContPost) (m2 : Mem)
    (os2 : OSState) (gw2 : GzWitness) (r : BitVec 64) (lv : BitVec 32),
    GzStateInv prog.tags gEnv m gw → GzraErrnoOk m os →
    DisjointFrom buf (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzraRdStR prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1) m os gw m2 os2 gw2 →
    r.toNat ≤ len.toNat → len.toNat < 2 ^ 31 → lv.toNat = r.toNat →
    (strict = true → os2.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzread (GzraPostWR gzraRetI32W 0 1 prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, buf, .int .u32 len]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf lv, stack := [], mem := m2,
        os := os2 } gzraReadZeroTail

theorem gzra_readExtra_get {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState} {file buf : Val} {len : BitVec 32}
    (h : GzraReadExtra prog gEnv m os [file, buf, .int .u32 len]) :
    (file = .null ∨ len.toNat = 0 ∨ len.toNat ≥ 1 <<< 31 ∨ Writable m buf len.toNat) ∧
    DisjointFrom buf (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (∀ gw : GzWitness, file = .ptr gw.gzBid 0 → GzStateInv prog.tags gEnv m gw →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      DisjointFrom buf (fun b => b ∈ gw.ownedList)) ∧ GzraErrnoOk m os := by
  obtain ⟨f', b', l', he, h1, h2, h3, h4⟩ := h
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, hl⟩ := he
  cases hl
  exact ⟨h1, h2, h3, h4⟩

theorem gzra_lv_toNat {r : BitVec 64} (h : r.toNat < 2 ^ 31) :
    (BitVec.ofInt IntKind.u32.bits
      (valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u64 r)))).toNat = r.toNat := by
  simp only [valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  omega

theorem gzra_coerce_read {m : Mem} (gz : BlockId) {bufPtr : Val} (hbufT : ValScalarTyped gzraVoidpTy bufPtr)
    (len : BitVec 32) :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_read.params.map (·.ty)) false
      [(.ptr gz 0, gzStateAnonTy.ptr), (bufPtr, CTy.void.ptr), (.int .u32 len, .int .u32)] =
      some [.ptr gz 0, bufPtr, .int .u64 (BitVec.setWidth 64 len)] := by
  have h1 : Sem.castVal m (.typedef "gz_statep" (.ptr gzStateAnonTy)) (.ptr gz 0) = some (.ptr gz 0) :=
    (vst_ptr (ty := .typedef "gz_statep" (.ptr gzStateAnonTy)) gz 0).castVal_self m
  have h2 := hbufT.castVal_self m
  have h3 : Sem.castVal m (.typedef "z_size_t" (.int .u64)) (.int .u32 len) =
      some (.int .u64 (BitVec.setWidth 64 len)) := by
    first
    | rfl
    | (simp [Sem.castVal, CTy.unqual, IntKind.signed, Sem.ofIntCast, IntKind.bits]; done)
    | (simp [Sem.castVal, CTy.unqual, IntKind.signed, Sem.ofIntCast, IntKind.bits]; rfl)
  dsimp only [gzreadTU_fn_gz_read, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard,
    Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure, List.take, List.drop]
  rw [h1, h2, h3]; rfl

theorem gzra_read_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cR : CallContract}
    (hcR : contracts "gz_read" = some cR) (hsymR : cR.sym = "gz_read") (hretR : cR.retTy = gzreadTU_fn_gz_read.retTy)
    (hptR : cR.paramTys = gzreadTU_fn_gz_read.params.map (·.ty)) (hvaR : cR.variadic = false)
    (HR : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzReadPre prog gEnv m0 os0 m1 os1 args →
      cR.pre m1 os1 args ∧ ∀ rv m2 os2, cR.post m1 os1 args rv m2 os2 → FrozenGzReadPostCohSH prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (HLE : GzraReadLenErrHyp prog gEnv m0 os0 strict contracts)
    (HZ : GzraReadZeroHyp prog gEnv m0 os0 strict contracts) :
    GzraReadTailHyp prog gEnv m0 os0 strict contracts := by
  intro m os buf len gw k m1 gw1 hgw hmode hext St hsub hR hbufT hbud hk
  unfold GzraReadZeroHyp gzraReadZeroTail at HZ
  unfold GzraReadLenErrHyp gzraReadLenErrBlock at HLE
  unfold gzraReadRest at HZ HLE ⊢
  dsimp only [gzreadTU_fn_gzread, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop] at HZ HLE ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_int rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine gzra_vcBinary_i32_lt ?_
  by_cases hneg : (BitVec.ofInt 32 (len.toNat : Int)).toInt < 0
  · have hc : Sem.cmpOrd .lt (BitVec.ofInt 32 (len.toNat : Int)).toInt (BitVec.ofInt 32 0).toInt = true := by
      simp only [Sem.cmpOrd, show (BitVec.ofInt 32 0).toInt = 0 from by decide, decide_eq_true_eq]; exact hneg
    rw [hc]
    refine vcBranch_int_ne_zero (by decide) ?_
    exact HLE m os buf len gw _ m1 gw1 hgw hmode St hR hbud hk
  · have hc : Sem.cmpOrd .lt (BitVec.ofInt 32 (len.toNat : Int)).toInt (BitVec.ofInt 32 0).toInt = false := by
      simp only [Sem.cmpOrd, show (BitVec.ofInt 32 0).toInt = 0 from by decide, decide_eq_false_iff_not]; exact hneg
    rw [hc]
    refine vcBranch_int_eq_zero rfl ?_
    have hlen : len.toNat < 2 ^ 31 := gzra_toInt_nonneg hneg
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk,
      show (gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len).lookup "len" = some (.int .u32 len, .int .u32) from rfl,
      vcDiscardAssignVarCont_some, vcExprR_cast_mk, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_read ?_
    (try dsimp only [CTy.unqual]); rw [hcR]
    refine ⟨hsymR, hretR.symm, by rw [hptR], hvaR.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, ?_, ?_⟩
    · rcases hbufT with h0 | ⟨b, o, h0⟩ <;> (subst h0; exact Val.noConfusion)
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hptR, hvaR, gzra_coerce_read gw.gzBid hbufT len]
    dsimp only
    have hg1 : gw1.gzBid = gw.gzBid := St.2.2.2.1
    obtain ⟨hwr, hdjE, hdjO, _⟩ := gzra_readExtra_get hext
    have hdjO' := hdjO gw rfl hgw hmode
    have hW : len.toNat ≠ 0 → Writable m buf len.toNat := fun h0 => by
      rcases hwr with hn | h0' | hge | hw
      · cases hn
      · exact absurd h0' h0
      · exfalso; simp only [Nat.reduceShiftLeft] at hge; omega
      · exact hw
    have hLn : (BitVec.setWidth 64 len).toNat = len.toNat := by have := len.isLt; simp; omega
    have hfp := St.2.1.1.2.2.2.2.2.2.2.2.2.2.1
    have hdj1 : DisjointFrom buf (fun b => b ∈ gw1.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) :=
      fun b hb hbad => hbad.elim (fun h1 => hdjO' b hb (hsub b h1)) (fun h2 => hdjE b hb h2)
    have hwr1 : (BitVec.setWidth 64 len).toNat = 0 ∨ Writable m1 buf (BitVec.setWidth 64 len).toNat := by
      rw [hLn]
      by_cases h0 : len.toNat = 0
      · exact Or.inl h0
      right
      obtain ⟨bb, off, blk, rfl, hbm, hperm, hin⟩ := hW h0
      have heq : m1.blocks bb = m.blocks bb := hfp.1 bb (by simp [hbm]) (fun hbad => by
        rcases hbad with h1 | h1 | h1 | h1 | h1 | h1
        · exact hdjO' bb rfl h1
        · exact hdjO' bb rfl (hsub bb h1)
        · exact h1
        · exact hdjE bb rfl (Or.inl h1)
        · exact hdjE bb rfl (Or.inr h1)
        · exact hdjE bb rfl (Or.inr h1))
      exact ⟨bb, off, blk, rfl, heq.trans hbm, hperm, hin⟩
    have hpreR : GzReadPre prog gEnv m0 os0 m1 os [.ptr gw.gzBid 0, buf, .int .u64 (BitVec.setWidth 64 len)] :=
      ⟨gw1, buf, _, by rw [hg1], St.1, hwr1, hdj1⟩
    refine ⟨(HR _ _ _ hbud hpreR).1, fun rv m2 os2 hpo => ?_⟩
    have hpoSH := (HR _ _ _ hbud hpreR).2 rv m2 os2 hpo
    have hpo' := hpoSH.1
    obtain ⟨r, gw2, hrv, hrle, hinvI, _, _, hb1, hb2, F2⟩ := hpo' gw1 buf (BitVec.setWidth 64 len) (by rw [hg1]) St.1
    subst hrv
    refine vcCast_int rfl ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    rw [show (gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len).lookup "len" = some (.int .u32 len, .int .u32) from rfl,
      vcDiscardAssignStepCont_some]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
    simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    have hrle' : r.toNat ≤ len.toNat := hLn ▸ hrle
    have hlv : (BitVec.ofInt IntKind.u32.bits
        (valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u64 r)))).toNat = r.toNat := by
      exact gzra_lv_toNat (Nat.lt_of_le_of_lt hrle' hlen)
    have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
      obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
    have FT := gzrd_frozenStep_trans hown St.2.1 F2
    have FT' := gzrd_frozenStep_mono (Y := gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1) (fun b hb => by
      rcases hb with hf | ⟨hpos, hpb⟩
      · exact hf.elim
      · refine ⟨hpb, ?_⟩
        obtain ⟨bb, off, blk, hbq, hbm, hperm, _⟩ := hW (fun h0 => absurd (hLn.trans h0) (Nat.pos_iff_ne_zero.mp hpos))
        subst hbq
        simp only [PtrBlock, Option.some.injEq] at hpb
        subst hpb
        exact ⟨blk, hbm, hperm⟩) FT
    have St2 : GzraRdStR prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1) m os gw m2 os2 gw2 :=
      ⟨gzrd_stepPre_of_post F2.1, FT', hinvI St.2.2.1, F2.1.2.2.1.trans hg1,
        fun rb h => let ⟨rb1, h1, l1⟩ := St.2.2.2.2.1 rb h; let ⟨rb2, h2, l2⟩ := hb1 rb1 h1; ⟨rb2, h2, Nat.le_trans l2 l1⟩,
        fun h => hb2 (St.2.2.2.2.2 h), fun hr => hpoSH.2 gw.gzBid buf _ rfl (hR hr)⟩
    exact HZ m os buf len gw k m2 os2 gw2 r _ hgw (gzra_readExtra_get hext).2.2.2 (gzra_readExtra_get hext).2.1 hmode St2 hrle' hlen hlv (fun hs => hb2 (hbud hs)) hk

end Zlib.Proof.GzreadApi
