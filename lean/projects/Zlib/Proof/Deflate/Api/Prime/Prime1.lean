import Zlib.Proof.Deflate.Api.Bound1
import Zlib.Proof.Deflate.Api.Prime.Flush

/-!
# `deflatePrime` body VC, prologue (`Zlib.Proof.DeflateApiPrime1`)

`deflatePrimeVC_of` proves `DeflatePrimeVC` from the remaining segment `PrimeRestSeg` (the
`pending_out` copy, the `need` check, the `do … while (bits)` loop and the final `return`).
The prologue covered here: the three declarations, `deflateStateCheck(strm)`, `s = strm->state`,
and the `bits` range check.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

noncomputable def primeSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (chkSpecs h userExt) (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).spec

theorem primeSpecs_chk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (primeSpecs h userExt).toContracts "deflateStateCheck" =
      some (deflateStateCheckSpec h userExt).spec.toCallContract := by
  have hs : (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).spec.sym = "_tr_flush_bits" :=
    (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).sym_eq
  dsimp only [primeSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hs]; decide)]
  have := chkSpecs_ctr h userExt
  rw [SpecEnv.toContracts_apply] at this
  exact this

theorem primeSpecs_flush {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (primeSpecs h userExt).toContracts "_tr_flush_bits" =
      some (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).spec.toCallContract := by
  have hs : (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).spec.sym = "_tr_flush_bits" :=
    (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).sym_eq
  dsimp only [primeSpecs]
  rw [SpecEnv.toContracts_apply, ← hs, Zlib.Proof.SpecEnv.insert_self]; rfl

theorem LocalEffect.pre_mu {m mc m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hmu : MemBlocksUnchanged m mc) (h : LocalEffect mc m' os os' mr mb a f) :
    LocalEffect m m' os os' mr mb a f :=
  ⟨Nat.le_trans hmu.1 h.1, h.2.1,
    fun b hs ht hm hf => (h.2.2.1 b (by rw [hmu.2 b]; exact hs) ht hm hf).trans (hmu.2 b),
    fun b blk hb ht hf => h.2.2.2.1 b blk ((hmu.2 b).trans hb) ht hf,
    fun b hf => let ⟨blk, h1, h2, h3⟩ := h.2.2.2.2.1 b hf; ⟨blk, (hmu.2 b).symm.trans h1, h2, h3⟩,
    fun b blk hn hs => let ⟨a1, a2, a3⟩ := h.2.2.2.2.2 b blk ((hmu.2 b).trans hn) hs
      ⟨Nat.le_trans hmu.1 a1, a2, a3⟩⟩

theorem PrimeMutPost.pre_mu {prog : Prog} {gEnv : Env} {m mc m' : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} (hmu : MemBlocksUnchanged m mc)
    (h : PrimeMutPost prog gEnv mc os (.ptr sb soff) m') : PrimeMutPost prog gEnv m os (.ptr sb soff) m' := by
  rcases h with hmu' | ⟨sb', so', dw, hp, hdw, hdw', heff, hslk⟩
  · exact Or.inl ⟨Nat.le_trans hmu.1 hmu'.1, fun b => (hmu'.2 b).trans (hmu.2 b)⟩
  · injection hp with h1 h2; subst h1 h2
    exact Or.inr ⟨_, _, dw, rfl, DeflateStateInv.congr_all (fun b => (hmu.2 b).symm) hdw, hdw',
      LocalEffect.pre_mu hmu heff, fun hs => hslk (hs.congr_block (hmu.2 _))⟩

theorem eraseList_append_pr (a b : List AnnStmt) :
    AnnStmt.eraseList (a ++ b) = AnnStmt.eraseList a ++ AnnStmt.eraseList b := by
  induction a with
  | nil => rfl
  | cons x t ih => simp only [List.cons_append, AnnStmt.eraseList_cons, ih]

def prBodyList : List CStmt :=
  match deflateTU_fn_deflatePrime.body with
  | .block l => l
  | _ => []

def prPreC : List CStmt :=
  match prBodyList with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: _ => [a0, a1, a2, a3, a4, a5]
  | _ => []

def prRestC : List CStmt :=
  match prBodyList with
  | _ :: _ :: _ :: _ :: _ :: _ :: rest => rest
  | _ => []

def prPreAnn : List AnnStmt := (annotateCStmtListAux {} 0 0 prPreC).1

def prRegs (stBid : BlockId) (bits value : BitVec IntKind.i32.bits) (strmPtr : Val) : RegEnv :=
  [("need", .undef, .int .i32),
   ("put", .undef, .int .i32),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("value", .int .i32 value, .int .i32),
   ("bits", .int .i32 bits, .int .i32),
   ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

/-- Remaining segment of `deflatePrime` after the `bits` range check: VC of the rest of the body. -/
def PrimeRestSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annRest : List AnnStmt) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (bits value : BitVec IntKind.i32.bits),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    0 ≤ bits.toInt → bits.toInt ≤ 16 →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      PrimeMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := prRegs dw.stBid bits value (.ptr sb soff), stack := [], mem := mc, os := os } annRest

set_option maxHeartbeats 12000000 in
theorem deflatePrime_vcFn_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annA : AnnStmt) (annTl : List AnnStmt)
    (hseg : PrimeRestSeg h userExt (annA :: annTl)) :
    vcFn prog zlibPointerConfig (primeSpecs h userExt) deflateTU_fn_deflatePrime
      (.block (prPreAnn ++ annA :: annTl))
      (DeflatePrimePre prog gEnv m0 os0) (DeflatePrimePost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  have hgz_chk : gEnv.lookup "deflateStateCheck" = none := h.base.gEnv_lookup_none "deflateStateCheck" (by decide)
  have hec_chk : Sem.enumConst? prog.tags "deflateStateCheck" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, bits, value, rfl, hst_or⟩
  dsimp only [deflateTU_fn_deflatePrime, prPreAnn, prPreC, prBodyList,
    annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.cons_append, List.nil_append]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  dapi_steps
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  simp only [hgz_chk, hec_chk, h.prog_fnProtos_deflateStateCheck]
  change match (primeSpecs h userExt).toContracts "deflateStateCheck" with
    | none => False | some spec => _
  rw [primeSpecs_chk h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq]; rfl, fchk.variadic_eq.symm, ?_⟩
  dapi_steps
  rcases hst_or with rfl | ⟨sb, soff, dw, rfl, htc, hdw, hsb_not, hsn⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [DeflateStateCheckReady, readField?] at hbad
    subst hrv1
    vc_auto
    exact ⟨rfl, hlib', .null, bits, value, _, rfl, rfl, Or.inl hmu⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad), ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · rcases hbad with hbad | hbad | hbad | hbad
        · cases hbad
        · rw [hdw.1.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.1] at hbad; cases hbad
      · exact hr
    subst hrv0
    dapi_steps
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hdw_c : DeflateStateInv prog.tags gEnv m_chk (.ptr sb soff) dw := DeflateStateInv.congr_all hmu.2 hdw
    have hst_f := hdw_c.1.2.2.1
    refine vcExprR_arrow_readField?_schema hok_s
      (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
      (sty := .typedef "z_stream" (.structTy "z_stream_s"))
      (fd := (zStreamSchema.field? "state").getD ⟨"", 0, .void, 0, 0⟩)
      rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hst_f ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte, Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨dw.stBid, 0, rfl⟩, ?_⟩; rintro _ rfl
    dapi_steps
    bz_steps
    have hpost5 : ∀ mm : Mem, MemBlocksUnchanged m mm → LibGlobalsOk prog gEnv m0 os0 mm os →
        DeflatePrimePost prog gEnv m0 os0 m os
          [Val.ptr sb soff, Val.int IntKind.i32 bits, Val.int IntKind.i32 value]
          (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 5).toInt))) mm os :=
      fun mm hm hl => ⟨rfl, hl, _, _, _, _, rfl, rfl, Or.inl hm⟩
    have h16 : (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 := by decide
    refine ⟨fun _ => ⟨fun _ => ⟨by decide, hpost5 _ hmu hlib'⟩, fun hc => False.elim (hc (by decide))⟩,
      fun hc1 => ⟨fun _ => ⟨fun _ => ⟨by decide, hpost5 _ hmu hlib'⟩, fun hc => False.elim (hc (by decide))⟩,
        fun hc2 => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩⟩
    have hb0 : 0 ≤ bits.toInt := by
      by_cases hlt : bits.toInt < 0
      · exact False.elim (hc1 (by rw [ite_eq_left_of_eq_true _ _ (by simp [hlt])]; decide))
      · omega
    have hb16 : bits.toInt ≤ 16 := by
      by_cases hgt : bits.toInt > (BitVec.ofInt IntKind.i32.bits 16).toInt
      · exact False.elim (hc2 (by rw [ite_eq_left_of_eq_true _ _ (by simp only [decide_eq_true hgt])]; decide))
      · omega
    exact hseg _ m_chk os sb soff dw bits value hlib' hdw_c hsb_not
      ((readNatField?_congr_block prog.tags (hmu.2 dw.stBid)).trans hsn) hb0 hb16
      (fun r m' hl hp => ⟨rfl, hl, _, _, _, r, rfl, rfl, PrimeMutPost.pre_mu hmu hp⟩)

/-- `DeflatePrimeVC` from the remaining segment `PrimeRestSeg`. -/
theorem deflatePrimeVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hrest : ∃ (annA : AnnStmt) (annTl : List AnnStmt),
      AnnStmt.eraseList (annA :: annTl) = prRestC ∧ PrimeRestSeg h userExt (annA :: annTl)) :
    DeflatePrimeVC h userExt := by
  obtain ⟨annA, annTl, her, hseg⟩ := hrest
  refine ⟨.block (prPreAnn ++ annA :: annTl), primeSpecs h userExt, ?_, deflatePrime_vcFn_pre h userExt annA annTl hseg⟩
  show CStmt.block (AnnStmt.eraseList (prPreAnn ++ annA :: annTl)) = _
  rw [eraseList_append_pr, her]
  rfl

end Zlib.Proof.DeflateApi
