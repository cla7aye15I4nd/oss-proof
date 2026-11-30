import Zlib.Proof.Deflate.Api.Prime.Prime6

/-!
# `deflatePrime` loop body, `_tr_flush_bits(s); value >>= put; bits -= put;`
(`Zlib.Proof.DeflateApiPrime7`, segment (d))
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

noncomputable def prFlushRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match prBitsRest prog gEnv m0 os0 with
  | _ :: _ :: rest => rest
  | _ => []

theorem prMeas_eq {tags : TypeEnv} {s : SymState} {st : BlockId} {b v : BitVec IntKind.i32.bits}
    {putV needV strmPtr : Val} {x : Int}
    (hr : s.regs = prRegsP st b v putV needV strmPtr)
    (hx : readIntField? tags s.mem (.ptr st 0) "internal_state" "bi_valid" = some x) :
    prMeas tags s = 2 * b.toNat + (if 8 ≤ x then 1 else 0) := by
  rcases s with ⟨r, stk, mm, oo⟩
  dsimp only at hr hx
  subst hr
  simp [prMeas, prRegsP, RegEnv.lookup, hx]

theorem readNatField?_of_readIntField?_nonneg_pr {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String}
    {v : Int} (h : readIntField? tags m p st fld = some v) (hv : 0 ≤ v) :
    readNatField? tags m p st fld = some v.toNat := by
  unfold readIntField? at h; unfold readNatField?
  cases hr : readField? tags m p st fld with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr] at h
    match x, h with
    | .int k bv, h =>
      simp only [bind, Option.bind, Option.some.injEq] at h ⊢
      subst h
      have hc := BitVec.toInt_eq_toNat_cond bv
      cases hk : k.signed
      · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq]
        split at hc <;> omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv]
    | .void, h | .undef, h | .ptr _ _, h | .null, h | .fnPtr _, h | .vaList _, h =>
      simp [bind, Option.bind] at h

theorem bv32_toNat_of_toInt_nonneg {x : BitVec IntKind.i32.bits} (h : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  have hlt := x.isLt
  rw [show (2:Nat) ^ IntKind.i32.bits = 4294967296 from rfl] at hlt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  by_cases hc : 2 * x.toNat < 2 ^ IntKind.i32.bits
  · simp only [hc, ↓reduceIte] at h ⊢
  · simp only [hc, ↓reduceIte] at h ⊢
    rw [show (2:Nat) ^ IntKind.i32.bits = 4294967296 from rfl] at h ⊢
    omega

theorem localEffect_owned_trans {m1 m2 m3 : Mem} {os : OSState} {S : BlockId → Prop}
    (h12 : LocalEffect m1 m2 os os [] S (fun _ => False) (fun _ => False))
    (h23 : LocalEffect m2 m3 os os [] S (fun _ => False) (fun _ => False)) :
    LocalEffect m1 m3 os os [] S (fun _ => False) (fun _ => False) := by
  have ht := LocalEffect.trans h12 h23
  have hf : (fun b => False ∨ (False ∧ (m1.blocks b).isSome = true)) = (fun _ : BlockId => False) :=
    funext fun b => by simp
  rw [hf] at ht
  refine ht.mono (fun _ _ h => by simpa using h) (fun _ h => by simpa using h) ?_ ?_
  · intro b hb; rcases hb with hb | hb | ⟨_, hb⟩
    · exact hb
    · exact hb
    · exact False.elim hb
  · intro b hb; rcases hb with ⟨hb, _⟩ | hb <;> exact hb

/-- Facts at `_tr_flush_bits(s)` in the loop body. -/
def PrimeFlushSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K' : ContPost) (s0 : SymState) (n : Nat) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (b v p : BitVec IntKind.i32.bits) (needV : Val) (bv : Int) (bw pend pbsz : Nat) (m1 mw : Mem),
    (∃ t, s0.regs.lookup "strm" = some (.ptr sb soff, t)) →
    PrimeMutPost prog gEnv s0.mem s0.os (.ptr sb soff) m1 →
    DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
    LocalEffect m1 mw s0.os s0.os [] (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) →
    (∀ fld, fld ∉ (["bi_valid", "bi_buf"] : List String) →
      readField? prog.tags mw (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld) →
    LibGlobalsOk prog gEnv m0 os0 mw s0.os →
    DeflateStateInvCore prog.tags gEnv mw (.ptr sb soff) dw → DeflateStateRestTail prog.tags mw dw →
    sb ∉ dw.ownedList →
    readField? prog.tags mw (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) →
    readNatField? prog.tags mw (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    readNatField? prog.tags mw (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bw →
    readNatField? prog.tags mw (.ptr dw.stBid 0) "internal_state" "pending" = some pend →
    readNatField? prog.tags mw (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz →
    (bw : Int) = bv + p.toInt → bw ≤ 16 →
    (pend : Int) + (bw + (b.toInt - p.toInt)) / 8 ≤ pbsz →
    0 ≤ p.toInt → p.toInt = min (16 - bv) b.toInt → b.toInt ≤ 16 →
    n = 2 * b.toNat + (if 8 ≤ bv then 1 else 0) →
    (∀ s2, PrimeBodyPost prog gEnv m0 os0 s0 n s2 → K'.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K'
      { regs := prRegsP dw.stBid b v (.int .i32 p) needV (.ptr sb soff), stack := [], mem := mw, os := s0.os }
      (prFlushRest prog gEnv m0 os0)

set_option maxHeartbeats 12000000 in
theorem primeFlushSeg_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : PrimeFlushSeg h userExt := by
  intro K' s0 n sb soff dw b v p needV bv bw pend pbsz m1 mw hstrm hmp1 hdw1 heffw hunw hlibw hcore htail hsb hpo hsn
    hbvw hpend hpbsz hbw hbw16 hbud hp0 hpmin hb16 hn hk
  let ftb := Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt
  have hgz_tb : gEnv.lookup "_tr_flush_bits" = none := h.base.gEnv_lookup_none "_tr_flush_bits" (by decide)
  have hec_tb : Sem.enumConst? prog.tags "_tr_flush_bits" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  dsimp only [prFlushRest, prBitsRest, annotateCStmtAux, prBodyC, prLoopC, prRestC, prBodyList,
    deflateTU_fn_deflatePrime, prCfg, annotateCStmtListAux, prRegsP]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  simp only [hgz_tb, hec_tb, h.prog_fnProtos__tr_flush_bits]
  change match (primeSpecs h userExt).toContracts "_tr_flush_bits" with
    | none => False | some spec => _
  rw [primeSpecs_flush h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨ftb.sym_eq.symm, ftb.retTy_eq.symm, by rw [ftb.paramTys_eq]; rfl, ftb.variadic_eq.symm, ?_⟩
  have hco : Sem.coerceCallArgs mw ftb.spec.paramTys ftb.spec.variadic
      [(.ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr dw.stBid 0] := by
    rw [ftb.paramTys_eq, ftb.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨dw.stBid, 0, rfl⟩)
  rw [hco]; dsimp only; rw [ftb.pre_eq]
  refine ⟨primeFlush_pre hlibw hcore htail hsb hbvw hpend hpbsz hpo hsn (by omega) hbw16, ?_⟩
  intro rv m2 os2 hpost
  rw [ftb.post_eq] at hpost
  obtain ⟨hos2, hlib2, hinv2, ⟨pend', bv', hp', hbv', hbv'8, hbudeq⟩, hun2, heff2⟩ :=
    primeFlush_post hcore hbvw hpend hbw16 hpost
  subst hos2
  bz_steps
  refine ⟨⟨hp0, by omega⟩, ⟨_, rfl⟩, ?_⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  bz_steps
  have hmin : IntKind.i32.minVal = -2147483648 := by decide
  have hmax : IntKind.i32.maxVal = 2147483647 := by decide
  have hpb : p.toInt ≤ b.toInt := by omega
  have hb0 : 0 ≤ b.toInt := by omega
  refine ⟨⟨decide_eq_true (by rw [hmin]; omega), decide_eq_true (by rw [hmax]; omega)⟩, ⟨_, rfl⟩, ?_⟩
  have hbp : (b - p).toInt = b.toInt - p.toInt := by
    rw [BitVec.toInt_sub, show (2:Nat) ^ IntKind.i32.bits = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  -- `bi_valid` in `m2`
  rcases hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, x, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, rx, _,
      _, _, _, _, _, _, kx0, kx16, _, _, _, _, _, _, _, _, _, _, _⟩
  have hxn := readNatField?_of_readIntField?_nonneg_pr rx kx0
  have hxe : x.toNat = bv' := Option.some.inj (hxn.symm.trans hbv')
  have hpbsz2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz := by
    unfold readNatField?; rw [hun2 "pending_buf_size" (by decide)]; exact hpbsz
  have hsn2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField?; rw [hun2 "sym_next" (by decide)]; exact hsn
  have hpo2 := (hun2 "pending_out" (by decide)).trans hpo
  have hmp2 : PrimeMutPost prog gEnv s0.mem s0.os (.ptr sb soff) m2 :=
    PrimeMutPost.trans hmp1 (Or.inr ⟨sb, soff, dw, rfl, hdw1, hinv2, localEffect_owned_trans heffw heff2, by
      intro hs1 a b' c d e f g k l n o g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
      have e1 : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
          readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
            readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
        fun fld hf => (hun2 fld hf).trans (hunw fld (fun hm => hf (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with h | h <;> simp [h])))
      unfold readNatField? at g1 g2 g3 g8 g9; unfold readIntField? at g4 g5 g7 g10 g11
      rw [e1 "sym_next" (by decide)] at g1; rw [e1 "sym_end" (by decide)] at g2
      rw [e1 "strstart" (by decide)] at g3; rw [e1 "block_start" (by decide)] at g4
      rw [e1 "level" (by decide)] at g5; rw [e1 "match_available" (by decide)] at g7
      rw [e1 "prev_length" (by decide)] at g8; rw [e1 "match_length" (by decide)] at g9
      rw [e1 "status" (by decide)] at g10; rw [e1 "last_flush" (by decide)] at g11
      rcases hdw1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, x1, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, rx1, _⟩
      obtain ⟨i1, i2, i3, _, hrest⟩ := hs1 a b' c d e x1 g k l n o g1 g2 g3 g4 g5 rx1 g7 g8 g9 g10 g11
      have hfx : f = x := Option.some.inj (g6.symm.trans rx)
      unfold readNatField?; rw [e1 "lookahead" (by decide)]
      exact ⟨i1, i2, i3, by subst hfx; omega, hrest⟩⟩)
  have hbudr := hbudeq (b.toInt - p.toInt).toNat
  have hbn := bv32_toNat_of_toInt_nonneg hb0
  have hbpn := bv32_toNat_of_toInt_nonneg (x := b - p) (by rw [hbp]; omega)
  rw [hbp] at hbpn
  refine hk _ ⟨⟨rfl, rfl, rfl, sb, soff, dw, b - p, v.sshiftRight p.toInt.toNat, .int .i32 p, needV, x, pend', pbsz,
    rfl, hstrm, hlib2, hinv2, hsb, hpo2, hsn2, rx, hp', hpbsz2, ?_, by rw [hbp]; omega, by rw [hbp]; omega, hmp2⟩, ?_⟩
  · rw [hbp]; omega
  · rintro b2 ⟨t, ht⟩ hne
    have e : (Val.int IntKind.i32 (b - p), CTy.int IntKind.i32) = (Val.int IntKind.i32 b2, t) := Option.some.inj ht
    injection e with e1; injection e1 with _ e2; subst e2
    rw [prMeas_eq rfl rx, hn]
    have hne' : (b - p).toInt ≠ 0 := fun h0 => hne (BitVec.eq_of_toInt_eq (by rw [h0]; rfl))
    rw [hbp] at hne'
    by_cases h8 : 8 ≤ bv
    · simp only [h8, ↓reduceIte]
      by_cases h8x : 8 ≤ x
      · omega
      · simp only [h8x, ↓reduceIte]; omega
    · simp only [h8, ↓reduceIte]
      by_cases h8x : 8 ≤ x
      · omega
      · simp only [h8x, ↓reduceIte]; omega

end Zlib.Proof.DeflateApi
