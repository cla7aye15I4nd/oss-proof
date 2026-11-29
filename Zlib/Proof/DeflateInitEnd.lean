import Zlib.Proof.DeflateResetKeepInv
import Zlib.Proof.LocalLift
import Zlib.Proof.AutoHelpers
import Zlib.Proof.InflateAux

/-!
# `deflateEnd` (`Zlib.Proof.DeflateInitEnd`)

`FrozenDeflateEndPost` states `r.toInt = 0 ∨ r.toInt = 1`, but `deflateEnd` returns
`Z_DATA_ERROR = -3` when `status == BUSY_STATE` (reachable under `DeflateStateInv`).
The local correction `DeflateEndPost2` / `FrozenDeflateEndPost2` uses `r.toInt = 0 ∨ r.toInt = -3`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Corrected `DeflateEndPost` (return value `0` or `Z_DATA_ERROR = -3`). -/
def DeflateEndPost2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff dw r, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -3) ∧
    (∀ b ∈ dw.ownedList, m'.blocks b = none) ∧
    readField? prog.tags m' strmPtr "z_stream_s" "state" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b ∈ dw.ownedList) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun _ => False)

/-- Corrected `FrozenDeflateEndPost`. -/
def FrozenDeflateEndPost2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateEndPost2 prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff dw, args = [.ptr sb soff] ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun b => b ∈ dw.ownedList)

/-- Read `strm->state->fld` from two `StructAt`s (z_stream and internal_state). -/
theorem dend_arrow2 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {fld : String} {b1 b2 : BlockId} {off1 : Int64} {pty : CTy}
    {vals1 vals2 : FieldVals} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs1 : StructAt prog.tags s.mem b1 off1 zStreamSchema true vals1)
    (hs2 : StructAt prog.tags s.mem b2 0 internalStateSchema true vals2)
    (hx : s.regs.lookup "strm" = some (.ptr b1 off1, pty))
    (hpty : isScalarPlaceTy pty = true) (hnmv : "strm" ∉ mv)
    (hptr : pty.unqual = .ptr (.typedef "z_stream" (.structTy "z_stream_s")))
    (hst : vals1 "state" = some (.ptr b2 0))
    (hf : internalStateSchema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hv : vals2 fld = some v)
    (hk : K v fd.ty.decay s mv []) :
    vcExprR prog cfg contracts baseEnv s mv [] (.arrow (.arrow (.var "strm") "state") fld) K := by
  cases s with
  | mk r stk m os =>
  rw [vcExprR_arrow_mk]
  refine vcExprR_arrow_var_structAt (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
    hx hpty hnmv hptr rfl hs1 (by deflate_schema_field_tac) (by decide) (fun _ h => by cases h) hst ?_
  dsimp only [CTy.decay, CTy.unqual]
  have hfl : fieldLayout? prog.tags (.structTy "internal_state") fld = some (fd.off, fd.ty) :=
    hs2.layoutOK.fieldLayout?_some rfl hf
  rw [hfl]
  have := hs2.vc_read_match (mv := mv) (mh := []) (K := K) hf hnonAgg (fun _ h => by cases h) hv hk
  simpa using this

theorem dend_ofInt_bmod (x : Int) :
    BitVec.ofInt IntKind.i32.bits (x.bmod (2 ^ IntKind.i32.bits)) = BitVec.ofInt IntKind.i32.bits x := by
  apply BitVec.eq_of_toInt_eq; simp only [BitVec.toInt_ofInt, Int.bmod_bmod]

theorem dend_blk {tags : TypeEnv} {mI mc : Mem} {osI os : OSState} {sb st b : BlockId} {soff : Int64}
    {v1 v2 : FieldVals} {fr : BlockId → Prop} {blk : Block}
    (sh : SymHeap2 tags mI osI mc os sb soff zStreamSchema v1 [] st 0 internalStateSchema v2 [] fr)
    (hb : mI.blocks b = some blk) (h1 : sb ≠ b) (h2 : st ≠ b) (hnf : ¬ fr b) :
    mc.blocks b = some blk :=
  (sh.eff.2.2.1 b (by simp [hb])
    (by rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact h1 hrb
        · exact h2 hrb) id hnf).trans hb

local macro "symheap_write_null1 " sh:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  try (unfold vcExprR; dsimp only)
  refine SymHeap1.vc_assign_eq_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro _ $sh))

/-- `strm` values in `deflateEnd`. -/
def dendV1 (st : BlockId) (op0 : Val) : FieldVals :=
  ((FieldVals.empty.set "state" (.ptr st 0)).set "zfree" (.fnPtr "zcfree")).set "opaque" op0

local macro "rd_strm " hs:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus exact List.not_mem_nil
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus (simp only [dendV1]; vc_field_vals_tac)))

def dendStrmTy : CTy := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr

def dendFree (fld : String) : AnnStmt :=
  .block [.ifStmt (((CExpr.var "strm").arrow "state").arrow fld)
    (.expr (((CExpr.var "strm").paren.arrow "zfree").paren.deref.paren.call
      [(CExpr.var "strm").paren.arrow "opaque",
       CExpr.cast (CTy.typedef "voidpf" CTy.void.ptr) (((CExpr.var "strm").arrow "state").arrow fld).paren]))
    none]

/-- One `TRY_FREE(strm, strm->state->fld)` step of `deflateEnd`. -/
theorem dend_tryFree {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {contracts : ContractEnv} {retTy : CTy} {k : ContPost}
    {mI mc : Mem} {osI os : OSState} {sb st b : BlockId} {soff : Int64} {op0 : Val}
    {v2 : FieldVals} {fr : BlockId → Prop} {fld : String} {fd : FieldDesc} {blkI blk : Block}
    {regs : RegEnv} {r1 : AnnStmt} {rest : List AnnStmt}
    (hctr_zcf : contracts "zcfree" = some (zcfreeCallSpec (userExt := userExt) h.base).toCallContract)
    (sh : SymHeap2 prog.tags mI osI mc os sb soff zStreamSchema (dendV1 st op0) []
      st 0 internalStateSchema v2 [] fr)
    (hop_ok : op0 = .null ∨ ∃ ob ooff, op0 = .ptr ob ooff)
    (hregs : regs = [("status", .int .i32 stv, .int .i32), ("strm", .ptr sb soff, dendStrmTy)])
    (hf : internalStateSchema.field? fld = some fd)
    (hfty : ∃ t, fd.ty = .ptr t)
    (hv2 : v2 fld = some (.ptr b 0))
    (hbI : mI.blocks b = some blkI) (hkI : blkI.kind = .heap)
    (hbc : mc.blocks b = some blk) (hk : blk.kind = .heap)
    (hne1 : sb ≠ b) (hne2 : st ≠ b)
    (hcont : ∀ m', SymHeap2 prog.tags mI osI m' os sb soff zStreamSchema (dendV1 st op0) []
        st 0 internalStateSchema v2 [] (fun x => fr x ∨ x = b) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
        { regs := regs, stack := [], mem := m', os := os } (r1 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := regs, stack := [], mem := mc, os := os } (dendFree fld :: r1 :: rest) := by
  subst hregs
  obtain ⟨t, ht⟩ := hfty
  rw [vcStmtListGen_cons_mk, dendFree, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk,
    vcStmtGen_ifStmt_none_mk]
  refine dend_arrow2 sh.s1 sh.s2 (by reg_lookup_tac) (by decide) List.not_mem_nil rfl
    (by simp [dendV1, FieldVals.set]) hf (by rw [ht]; rfl) hv2 ?_
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  (try vc_steps)
  rw [vcExprR_arrow_paren]
  rd_strm sh.s1
  dsimp only [CTy.decay, CTy.unqual]
  change match contracts "zcfree" with | none => False | some spec => _
  rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  rd_strm sh.s1
  unfold vcCallArgs; vc_step
  refine dend_arrow2 sh.s1 sh.s2 (by reg_lookup_tac) (by decide) List.not_mem_nil rfl
    (by simp [dendV1, FieldVals.set]) hf (by rw [ht]; rfl) hv2 ?_
  vc_steps
  have hco_zcf : Sem.coerceCallArgs mc (zcfreeCallSpec (userExt := userExt) h.base).paramTys
      (zcfreeCallSpec (userExt := userExt) h.base).variadic
      [(op0, .ptr .void), (.ptr b 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr b 0] := by
    have hp_zcf : (zcfreeCallSpec (userExt := userExt) h.base).paramTys =
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
    have hv_zcf : (zcfreeCallSpec (userExt := userExt) h.base).variadic = false := rfl
    rw [hp_zcf, hv_zcf]
    rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  erw [hco_zcf]; dsimp only
  refine ⟨⟨op0, .ptr b 0, rfl, hop_ok, Or.inr ⟨b, blk, rfl, hbc, hk⟩⟩, ?_⟩
  intro rv_z m_z os_z hpo_z
  rcases hpo_z with ⟨hos_z, _, hzc⟩; subst os_z
  rcases hzc with ⟨hbad, _⟩ | ⟨wb', _, hpeq, _, _, hnext_z, hnone_z, hoth_z⟩
  · cases hbad
  injection hpeq with h1 _; subst h1
  have sh' := sh.step_freeHeap hne1 hne2 hbI hkI hbc hnext_z hnone_z hoth_z
  (try vc_steps)
  exact hcont _ sh'

theorem dend_le_norm {m m' : Mem} {os os' : OSState} {mr mr' : List (BlockId × Nat × Nat)}
    {mb al fr fr' : BlockId → Prop}
    (h : LocalEffect m m' os os' mr mb al fr)
    (hmb : ∀ b, mb b → fr b) (hal : ∀ b, ¬ al b)
    (hmr : ∀ b i, InMutRanges mr b i → InMutRanges mr' b i)
    (hmrt : ∀ b, TouchesBlock mr b → TouchesBlock mr' b)
    (hfr : ∀ b, fr b ↔ fr' b) :
    LocalEffect m m' os os' mr' (fun _ => False) (fun _ => False) fr' := by
  rcases h with ⟨hn, hos, hp, hm, hf, ha⟩
  refine ⟨hn, hos, ?_, ?_, ?_, ?_⟩
  · intro b hs hnt _ hnf
    have hnf' : ¬ fr b := fun h => hnf ((hfr b).1 h)
    exact hp b hs (fun ht => hnt (hmrt b ht)) (fun hmb' => hnf' (hmb b hmb')) hnf'
  · intro b blk hb htm hnf
    have hnf' : ¬ fr b := fun h => hnf ((hfr b).1 h)
    by_cases ht1 : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, hbytes⟩ := hm b blk hb ht1 hnf'
      exact ⟨blk', hb', hmeta, fun _ i hni => hbytes (fun hmb' => hnf' (hmb b hmb')) i (fun h => hni (hmr b i h))⟩
    · have := hp b (by simp [hb]) (fun h => ht1 (Or.inl h)) (fun h => ht1 (Or.inr h)) hnf'
      exact ⟨blk, this.trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩
  · intro b hb; exact hf b ((hfr b).2 hb)
  · intro b blk hn hs
    obtain ⟨g1, g2, g3⟩ := ha b blk hn hs
    exact ⟨g1, g2, g3.imp id (fun h => absurd h.1 (hal b))⟩

theorem dend_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m6 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {vals6 : FieldVals}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hsb : sb ∉ dw.ownedList)
    (heff_tot : LocalEffect m m6 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun b => b ∈ dw.ownedList))
    (hs6 : StructAt prog.tags m6 sb soff zStreamSchema true vals6)
    (hv6 : vals6 "state" = some .null)
    (r : BitVec IntKind.i32.bits) (hr : r.toInt = 0 ∨ r.toInt = -3) :
    FrozenDeflateEndPost2 prog gEnv m0 os0 m os [.ptr sb soff] (.int .i32 r) m6 os := by
  have hown_heap : ∀ b ∈ dw.ownedList, ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap := by
    intro b hb
    obtain ⟨blk, hb1, hk, _⟩ := heff_tot.2.2.2.2.1 b hb
    exact ⟨blk, hb1, hk⟩
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m6 os := by
    rcases htc with ⟨_, _, sblk0, hpt, hsb0, hsp0, _, _⟩; cases hpt
    exact LibGlobalsOk.of_localEffect_heaps hlib heff_tot (fun _ hb => False.elim hb)
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ⟨sblk0, hsb0, hsp0⟩)
  have hsoff_ge0 : 0 ≤ soff.toInt := by
    rcases htc with ⟨_, _, _, hpt, _, _, hin0, _⟩; cases hpt; exact (inBounds_iff.mp hin0).1
  have hsp_st : StackPostPreserved m m6 (fun b => PtrBlock (.ptr sb soff) = some b) := by
    refine ⟨heff_tot.1, fun b blk hbm hk => ?_⟩
    have hnf : b ∉ dw.ownedList := fun hm => by
      obtain ⟨_, hhb, hhk⟩ := hown_heap b hm; rw [hbm] at hhb; cases hhb; rw [hk] at hhk; cases hhk
    refine ⟨fun hne => ?_, ?_⟩
    · have hnt : ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b := by
        rintro ⟨r, hr, hrb⟩; rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb
        exact hne (by simp [PtrBlock, hrb])
      exact (heff_tot.2.2.1 b (by simp [hbm]) hnt id hnf).trans hbm
    by_cases hxb : b = sb
    · subst b
      obtain ⟨blk', hbm', hmeta, _⟩ := heff_tot.2.2.2.1 sb blk hbm (Or.inl ⟨_, .head _, rfl⟩) hnf
      exact ⟨blk', hbm', hmeta.2.2.2.1.trans hk⟩
    · have hnt : ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b := by
        rintro ⟨r, hr, hrb⟩; rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb
        exact hxb hrb.symm
      exact ⟨blk, (heff_tot.2.2.1 b (by simp [hbm]) hnt id hnf).trans hbm, hk⟩
  have hfp : ∀ b, (m.blocks b).isSome = true → ¬ (b = sb ∨ b ∈ dw.ownedList) →
      ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∧ ¬ False ∧ ¬ b ∈ dw.ownedList := by
    intro b _ hna
    refine ⟨?_, id, fun hf => hna (Or.inr hf)⟩
    rintro ⟨r, hr, hrb⟩; rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb
    exact hna (Or.inl hrb.symm)
  refine ⟨?_, sb, soff, dw, rfl, hinv, heff_tot⟩
  exact ⟨rfl, hlib', .ptr sb soff, sb, soff, dw, r, rfl, rfl, hinv, rfl, hr,
    fun b hb => by obtain ⟨_, _, _, hn⟩ := heff_tot.2.2.2.2.1 b hb; exact hn,
    hs6.readField?_eq (fld := "state") (v := .null) rfl (by deflate_schema_field_tac) hv6,
    LocalEffect.to_preservesOutsideRange heff_tot id hsb (fun i hin => by
      rcases hin with ⟨r, hr, _, hlo, hhi⟩
      rcases List.mem_singleton.mp hr with rfl
      dsimp only at hlo hhi; omega),
    LocalEffect.to_framePreserved heff_tot hfp (fun _ _ _ => id),
    hsp_st, LocalEffect.to_noHeapLeak heff_tot (fun _ h => False.elim h)⟩

def deflateEndAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_deflateEnd.body

theorem deflateEndAnn_erase :
    deflateEndAnn.erase = deflateTU_fn_deflateEnd.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateEnd.body

noncomputable def deflateEndSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (deflateStateCheckSpec h userExt).spec)
    (zcfreeCallSpec h.base)

theorem deflateEnd_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (deflateEndSpecs h userExt)
      deflateTU_fn_deflateEnd deflateEndAnn
      (DeflateEndPre prog gEnv m0 os0) (FrozenDeflateEndPost2 prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  have hsym_chk : fchk.spec.sym = "deflateStateCheck" := fchk.sym_eq
  have hsym_zcf : fzcf.sym = "zcfree" := rfl
  have hctr_zcf : (deflateEndSpecs h userExt).toContracts "zcfree" = some fzcf.toCallContract := by
    dsimp only [deflateEndSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_zcf, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (deflateEndSpecs h userExt).toContracts "deflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [deflateEndSpecs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ fzcf.sym; rw [hsym_zcf]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, sb, soff, dw, rfl, rfl, htc, hinv, hsb, hfresh⟩
  dsimp only [deflateTU_fn_deflateEnd, deflateEndAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateEnd, List.nil_append, h.globalEnv_eq]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  show vcStmtListGen _ _ _ _ _ _ _ _ _
  have hcore := hinv.1
  have hscr := hcore.toStateCheckReady
  -- `if (deflateStateCheck(strm)) return Z_STREAM_ERROR;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_chk, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
      [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
    rw [fchk.paramTys_eq, fchk.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fchk.pre_eq]
  refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hscr⟩⟩⟩, ?_⟩
  intro rv0 mc osc hpo0
  rw [fchk.post_eq] at hpo0
  rcases hpo0 with ⟨hmu, rfl, hlibc, strm', hargs', hdisj⟩
  injection hargs' with e; subst e
  have hrv0 : rv0 = .int .i32 0 := by
    rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
    · exfalso
      rcases hbad with h0 | h0 | h0 | h0
      · cases h0
      · rw [hscr.2.1] at h0; cases h0
      · rw [hscr.2.2.1] at h0; cases h0
      · rw [hscr.1] at h0; cases h0
    · exact hr
  subst hrv0
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  rcases hcore with ⟨hnd, hstH, hstF, hzaF, hzfF, ⟨op0, hopF, hop_ok⟩, _, _, ⟨status, hstatF, hstatMem⟩, _, _, _,
    hwin, hpbuf, _⟩
  rcases hwin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwinF, hwinH, hprevF, hprevH, _, _, hhash, _⟩
  rcases hhash with ⟨_, _, _, _, _, hblk, _, _, _, _, _, _, _, _, _, _, _, _, hheadF, hhb, hhk, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pblk, _, _, hpbF, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hpb, hpbk, _⟩ := hpbuf
  have hsb' : sb ≠ dw.stBid := fun e => hsb (e ▸ by simp [DeflateWitness.ownedList])
  have hs1 := (((typedCell_to_structAt_zStream h htc).withField (fld := "state") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hstF)).withField (fld := "zfree")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hzfF)).withField
    (fld := "opaque") (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hopF)
  obtain ⟨_, _, hstat_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) hstatF
  have hs2 := (((((DeflateStateCheckReady.to_structAt_empty h hscr).withField (fld := "status")
    (by deflate_schema_field_tac) (by exact hstat_rv)).withField (fld := "pending_buf") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hpbF)).withField (fld := "head")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hheadF)).withField
    (fld := "prev") (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hprevF)).withField
    (fld := "window") (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hwinF)
  have sh0 := (SymHeap2.init (os := osc) hsb' hs1 hs2).step_roExt (MemUnchanged.roExt hmu)
  refine dend_arrow2 sh0.s1 sh0.s2 (by reg_lookup_tac) (by decide) List.not_mem_nil rfl
    (by simp [FieldVals.set]) (by deflate_schema_field_tac) (by decide) (by vc_field_vals_tac) ?_
  refine ⟨List.not_mem_nil, ?_⟩
  dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, CTy.decay,
    vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?, vcBindVal]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  rw [show vcPureCast? (CTy.int IntKind.i32) (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits status)) =
    some (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits status)) from by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
        dend_ofInt_bmod]]
  dsimp only
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | trivial, ?_⟩
  intro bv' hbv'; subst hbv'
  obtain ⟨prblk, hprb, hprk, _⟩ := hprevH
  obtain ⟨wnblk, hwnb, hwnk, _⟩ := hwinH
  have nd : ∀ a b, a ∈ dw.ownedList → b ∈ dw.ownedList → a = b ∨ a ≠ b := fun a b _ _ => Classical.em _ |>.elim Or.inl Or.inr
  have n_sp : dw.stBid ≠ dw.pbufBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_sh : dw.stBid ≠ dw.headBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_sv : dw.stBid ≠ dw.prevBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_sw : dw.stBid ≠ dw.winBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_ph : dw.pbufBid ≠ dw.headBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_pv : dw.pbufBid ≠ dw.prevBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_pw : dw.pbufBid ≠ dw.winBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_hv : dw.headBid ≠ dw.prevBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_hw : dw.headBid ≠ dw.winBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have n_vw : dw.prevBid ≠ dw.winBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd
  have b_p : sb ≠ dw.pbufBid := fun e => hsb (e ▸ by simp [DeflateWitness.ownedList])
  have b_h : sb ≠ dw.headBid := fun e => hsb (e ▸ by simp [DeflateWitness.ownedList])
  have b_v : sb ≠ dw.prevBid := fun e => hsb (e ▸ by simp [DeflateWitness.ownedList])
  have b_w : sb ≠ dw.winBid := fun e => hsb (e ▸ by simp [DeflateWitness.ownedList])
  clear nd
  refine dend_tryFree h userExt hctr_zcf sh0 hop_ok rfl (by deflate_schema_field_tac) (by exact ⟨_, rfl⟩)
    (by vc_field_vals_tac) hpb hpbk ((hmu.2 _).trans hpb) hpbk b_p n_sp (fun m1 sh1 => ?_)
  refine dend_tryFree h userExt hctr_zcf sh1 hop_ok rfl (by deflate_schema_field_tac) (by exact ⟨_, rfl⟩)
    (by vc_field_vals_tac) hhb hhk (dend_blk sh1 hhb b_h n_sh (by rintro (h' | h'); exact h'; exact n_ph h'.symm))
    hhk b_h n_sh (fun m2 sh2 => ?_)
  refine dend_tryFree h userExt hctr_zcf sh2 hop_ok rfl (by deflate_schema_field_tac) (by exact ⟨_, rfl⟩)
    (by vc_field_vals_tac) hprb hprk (dend_blk sh2 hprb b_v n_sv
      (by rintro ((h' | h') | h'); exact h'; exact n_pv h'.symm; exact n_hv h'.symm))
    hprk b_v n_sv (fun m3 sh3 => ?_)
  refine dend_tryFree h userExt hctr_zcf sh3 hop_ok rfl (by deflate_schema_field_tac) (by exact ⟨_, rfl⟩)
    (by vc_field_vals_tac) hwnb hwnk (dend_blk sh3 hwnb b_w n_sw
      (by rintro (((h' | h') | h') | h'); exact h'; exact n_pw h'.symm; exact n_hw h'.symm; exact n_vw h'.symm))
    hwnk b_w n_sw (fun m4 sh4 => ?_)
  obtain ⟨stblk, hstb, hstk, _⟩ := hstH
  obtain ⟨stblk4, hstb4, hmeta4, _⟩ := sh4.eff.2.2.2.1 dw.stBid stblk hstb
    (Or.inl ⟨_, .tail _ (.head _), rfl⟩) sh4.notFreed2
  have hstk4 : stblk4.kind = .heap := hmeta4.2.2.2.1.trans hstk
  -- `ZFREE(strm, strm->state);`
  vc_steps
  rw [vcExprR_arrow_paren]
  rd_strm sh4.s1
  dsimp only [CTy.decay, CTy.unqual]
  change match (deflateEndSpecs h userExt).toContracts "zcfree" with | none => False | some spec => _
  rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  rd_strm sh4.s1
  unfold vcCallArgs; vc_step
  rd_strm sh4.s1
  vc_steps
  have hco_zcf : Sem.coerceCallArgs m4 fzcf.paramTys fzcf.variadic
      [(op0, .ptr .void), (.ptr dw.stBid 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr dw.stBid 0] := by
    have hp_zcf : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
    have hv_zcf : fzcf.variadic = false := rfl
    rw [hp_zcf, hv_zcf]
    rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  erw [hco_zcf]; dsimp only
  refine ⟨⟨op0, .ptr dw.stBid 0, rfl, hop_ok, Or.inr ⟨dw.stBid, stblk4, rfl, hstb4, hstk4⟩⟩, ?_⟩
  intro rv_z m5 os_z hpo_z
  rcases hpo_z with ⟨hos_z, _, hzc⟩; subst os_z
  rcases hzc with ⟨hbad, _⟩ | ⟨st', _, hpeq, _, _, hnext5, hnone5, hoth5⟩
  · cases hbad
  injection hpeq with h1 _; subst h1
  have heffA := sh4.eff_range1_block2.step_freeHeap hstb hstk hstb4 hnext5 hnone5 hoth5
  have hs5 := sh4.s1.of_blocks_eq (hoth5 sb hsb')
  have sh5 := SymHeap1.init (os := osc) hs5
  (try vc_unfold_to_loop); symheap_write; vc_steps
  symheap_write_null1 sh5 , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
  vc_steps
  have heff_tot := dend_le_norm (mr' := [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)])
    (fr' := fun b => b ∈ dw.ownedList) (heffA.trans sh5.eff)
    (by rintro b (rfl | h' | ⟨_, h'⟩)
        · exact Or.inl (Or.inr rfl)
        · exact h'.elim
        · exact h'.1.elim)
    (fun b h' => by rcases h' with ⟨⟨h', _⟩, _⟩ | h' <;> exact h')
    (fun b i ⟨r, hr, h'⟩ => ⟨r, by rcases List.mem_append.mp hr with h'' | h'' <;> exact h'', h'⟩)
    (fun b ⟨r, hr, h'⟩ => ⟨r, by rcases List.mem_append.mp hr with h'' | h'' <;> exact h'', h'⟩)
    (fun b => ⟨fun h' => by
        rcases h' with (((((h' | h') | h') | h') | h') | h') | ⟨h', _⟩ <;>
          first | exact h'.elim | (subst h'; simp [DeflateWitness.ownedList]),
      fun h' => by
        simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
  exact ⟨fun _ => ⟨⟨by decide, by decide⟩, dend_post hlib htc hinv hsb heff_tot sh5.sAt
      (by simp [FieldVals.set]) _ (Or.inr (by decide))⟩,
    fun _ => dend_post hlib htc hinv hsb heff_tot sh5.sAt (by simp [FieldVals.set]) _ (Or.inl (by decide))⟩

theorem deflateEnd_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenDeflateEndPost2 prog gEnv m0 os0 m os args rv m1 os') :
    FrozenDeflateEndPost2 prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hos, hlib, strmPtr, sb, soff, dw, r, harg, hsp, hinv, hret, hr, hnone, hst, hpres, hfp,
    hspp, hnhl⟩, sbF, soffF, dwF, hargF, hinvF, heff⟩
  subst hsp
  exact ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr sb soff, sb, soff, dw, r, harg, rfl, hinv, hret, hr,
    fun b hb => (hblks b).trans (hnone b hb), (readField?_congr_block prog.tags (hblks sb)).trans hst,
    PreservesOutsideRange.congr_blocks_right hblks hpres, FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hspp, NoHeapLeak.congr_blocks_right hblks hnhl⟩,
    sbF, soffF, dwF, hargF, hinvF, heff.post_ext hle hblks⟩

theorem deflateEndPre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateEndPre prog gEnv m0 os0 m_clean os args) :
    DeflateEndPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, sb, soff, dw, rfl, rfl, htc, hinv, hsb, hfresh⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  exact ⟨hslot.libGlobalsOk hlib, _, sb, soff, dw, rfl, rfl,
    ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
    Zlib.Proof.TreesCore.stackSlotExt_deflateStateInv h hslot hinv, hsb, hfresh⟩

theorem deflateEnd_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (_hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : DeflateEndPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateEndPost2 prog gEnv m0 os0 m os args rv m_after os') :
    FrozenDeflateEndPost2 prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hp with ⟨hlib_c, _, sb_c, soff_c, dw_c, rfl, rfl, htc, _, _, _⟩
  rcases hpo with ⟨⟨hos, hlib_a, strmPtr, sb, soff, dw, r, harg, hsp, hinv, hret, hr, hnone, hst, hpres, hfp,
    hspp, hnhl⟩, sbF, soffF, dwF, hargF, hinvF, heff⟩
  subst hsp
  injection harg with e1; injection e1 with e1a e1b; subst sb_c soff_c
  injection hargF with e2; injection e2 with e2a e2b; subst sbF soffF
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hsb_not : sb ∉ bs := hslot.not_mem_of_some hsblk0
  have hsb_d : (dropBlks m_after bs).blocks sb = m_after.blocks sb := dropBlks_blocks_not_mem m_after bs hsb_not
  have hown_not : ∀ b ∈ dw.ownedList, b ∉ bs := fun b hb hm => by
    obtain ⟨b0, hb0, hk0, _⟩ := hinv.owned_heap b hb
    obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hm
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  have hownF_not : ∀ b ∈ dwF.ownedList, b ∉ bs := fun b hb hm => by
    obtain ⟨b0, hb0, hk0, _⟩ := hinvF.owned_heap b hb
    obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hm
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  exact ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a), .ptr sb soff, sb, soff, dw, r, rfl, rfl,
    Zlib.Proof.TreesCore.stackSlotExt_deflateStateInv_back hslot hsb_not hinv, hret, hr,
    fun b hb => (dropBlks_blocks_not_mem m_after bs (hown_not b hb)).trans (hnone b hb),
    (readField?_congr_block prog.tags hsb_d).trans hst,
    hslot.drop_preservesOutsideRange hsb_not hpres,
    Zlib.Proof.TreesCore.FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp,
    hslot.drop_noHeapLeak hnhl⟩,
    sb, soff, dwF, rfl, Zlib.Proof.TreesCore.stackSlotExt_deflateStateInv_back hslot hsb_not hinvF,
    LocalEffect.post_drop hslot heff (fun b hb hf => hownF_not b hf hb)⟩

/-- `FrozenCallSpec` for `deflateEnd` (against the corrected `FrozenDeflateEndPost2`). -/
noncomputable def deflateEndSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateEnd
      (DeflateEndPre prog gEnv m0 os0) (FrozenDeflateEndPost2 prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateEndSpecs h userExt)
    deflateTU_fn_deflateEnd deflateEndAnn
    (DeflateEndPre prog gEnv m0 os0) (FrozenDeflateEndPost2 prog gEnv m0 os0)
    h.prog_fns_deflateEnd deflateEndAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateEnd] at hp; subst hp; rfl)
    (Or.inl rfl) ?heff deflateEnd_post_ext (deflateEndPre_mono h) deflateEnd_post_drop
    (deflateEnd_vcFn h userExt)
  rintro m_clean m m' os os' args rv bs hslot
    ⟨_, _, sb_c, soff_c, _, rfl, rfl, htc, _, _, _⟩
    ⟨_, sb, soff, dwF, hargF, _, heff⟩
  injection hargF with e2; injection e2 with e2a e2b; subst sb_c soff_c
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  refine ⟨_, _, _, _, heff, fun x hx => ⟨fun ht => ?_, id⟩⟩
  rcases ht with ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr
  dsimp only at hrb; subst hrb; exact hslot.not_mem_of_some hsblk0 hx

/-! ## Core spec including the `strm == Z_NULL` case (`StreamAlive` admits `NULL`) -/

def DeflateEndCorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  (LibGlobalsOk prog gEnv m0 os0 m os ∧ args = [.null]) ∨ DeflateEndPre prog gEnv m0 os0 m os args

def DeflateEndCorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  (args = [.null] ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
    (∃ r, ret = .int .i32 r ∧ r.toInt = -2) ∧ MemBlocksUnchanged m m') ∨
  FrozenDeflateEndPost2 prog gEnv m0 os0 m os args ret m' os'

theorem deflateEndCore_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (deflateEndSpecs h userExt)
      deflateTU_fn_deflateEnd deflateEndAnn
      (DeflateEndCorePre prog gEnv m0 os0) (DeflateEndCorePost prog gEnv m0 os0) := by
  have hmain := deflateEnd_vcFn h userExt
  rw [vcFn_nonVoid rfl rfl rfl] at hmain ⊢
  intro m os args hty hlen hpre
  rcases hpre with ⟨hlib, rfl⟩ | hpre
  rotate_left
  · refine vcStmtGen_mono ?_ (hmain m os _ hty hlen hpre)
    exact ⟨fun _ hj => Or.inr hj, fun _ h => h, fun _ h => h, fun _ _ _ h => Or.inr h, fun _ _ h => h⟩
  let fchk := deflateStateCheckSpec h userExt
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  have hsym_chk : fchk.spec.sym = "deflateStateCheck" := fchk.sym_eq
  have hsym_zcf : fzcf.sym = "zcfree" := rfl
  have hctr_chk : (deflateEndSpecs h userExt).toContracts "deflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [deflateEndSpecs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ fzcf.sym; rw [hsym_zcf]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  dsimp only [deflateTU_fn_deflateEnd, deflateEndAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateEnd, List.nil_append, h.globalEnv_eq]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  show vcStmtListGen _ _ _ _ _ _ _ _ _
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_chk, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
      [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
    rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
  rw [hco]; dsimp only; rw [fchk.pre_eq]
  refine ⟨⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
  intro rv_chk m_chk os_chk hpo_chk
  rw [fchk.post_eq] at hpo_chk
  rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
  injection hargs' with hp'; subst hp'
  have hrv1 : rv_chk = .int .i32 1 := by
    rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
    · exact hr
    · simp [DeflateStateCheckReady, readField?] at hbad
  subst hrv1
  vc_steps
  exact ⟨fun _ => ⟨⟨by decide, by decide⟩, Or.inl ⟨rfl, rfl, hlib', ⟨_, rfl, by decide⟩, hmu⟩⟩,
    fun hc => False.elim (hc (by decide))⟩

noncomputable def deflateEndCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateEnd
      (DeflateEndCorePre prog gEnv m0 os0) (DeflateEndCorePost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateEndSpecs h userExt)
    deflateTU_fn_deflateEnd deflateEndAnn
    (DeflateEndCorePre prog gEnv m0 os0) (DeflateEndCorePost prog gEnv m0 os0)
    h.prog_fns_deflateEnd deflateEndAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateEnd] at hp; subst hp; rfl)
    (Or.inl rfl) ?heff ?ext ?mono ?drop (deflateEndCore_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot hpre hpost
    rcases hpost with ⟨rfl, rfl, _, _, hmu⟩ | hpost
    · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
        LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
    rcases hpre with ⟨_, rfl⟩ | ⟨_, _, sb_c, soff_c, _, rfl, rfl, htc, _, _, _⟩
    · rcases hpost with ⟨_, _, _, _, hargF, _⟩; cases hargF
    rcases hpost with ⟨_, sb, soff, dwF, hargF, _, heff⟩
    injection hargF with e2; injection e2 with e2a e2b; subst sb_c soff_c
    rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
    refine ⟨_, _, _, _, heff, fun x hx => ⟨fun ht => ?_, id⟩⟩
    rcases ht with ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr
    dsimp only at hrb; subst hrb; exact hslot.not_mem_of_some hsblk0 hx
  case ext =>
    rintro m0' m1 m2 os0' os' args rv hle hblks hpo
    rcases hpo with ⟨ha, hos, hlib, hr, hmu⟩ | hpo
    · exact Or.inl ⟨ha, hos, LibGlobalsOk.congr_blocks hblks hlib, hr,
        ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩
    · exact Or.inr (deflateEnd_post_ext hle hblks hpo)
  case mono =>
    rintro m_clean m os args bs hslot (⟨hlib, rfl⟩ | hp)
    · exact Or.inl ⟨hslot.libGlobalsOk hlib, rfl⟩
    · exact Or.inr (deflateEndPre_mono h hslot hp)
  case drop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk hp hpo
    rcases hpo with ⟨rfl, hos, hlib_a, hr, hmu⟩ | hpo
    · rcases hp with ⟨hlib_c, _⟩ | ⟨_, _, _, _, _, hba, hbad, _⟩
      · exact Or.inl ⟨rfl, hos, hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a), hr,
          hslot.drop_memBlocksUnchanged hmu⟩
      · injection hba with hba'; subst hba'; cases hbad
    · rcases hp with ⟨_, rfl⟩ | hp
      · rcases hpo with ⟨_, _, _, _, hargF, _⟩; cases hargF
      · exact Or.inr (deflateEnd_post_drop hslot hstk hp hpo)

end Zlib.Proof
