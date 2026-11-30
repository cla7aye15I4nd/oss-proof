import Zlib.Proof.Deflate.Init.Init2Seg4a

/-!
# `deflateInit2_` segment 4 building blocks (`Zlib.Proof.DeflateInit2Seg4b`): `prev` / `head` allocations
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

local macro "set_simp_r" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "cast_r" : tactic => `(tactic|
  first
  | rfl
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
      dend_ofInt_bmod]))

local macro "lk_simp" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "cast_tac" : tactic => `(tactic|
  first
  | rfl
  | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]))

local macro "typed_tac" : tactic => `(tactic|
  (simp only [ValScalarTyped, CTy.unqual]
   first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro))

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "eq2z " sh:term " , " fld:term " , " hz:term : tactic => `(tactic| (
  apply d3_eq2Z $sh $hz (fld := $fld)
  focus deflate_schema_field_tac
  focus dz_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1z " sh:term " , " fld:term " , " hz:term : tactic => `(tactic| (
  apply d3_eq1Z $sh $hz (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq2 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq1 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))


/-- `s->prev = (Posf *)ZALLOC(strm, s->w_size, sizeof(Pos));` -/
theorem d4_prev {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (mI mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (me ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (op1 : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (v1 v2 : FieldVals) (w1 w2 : List String)
    (sh : SymHeap2 prog.tags mI os mc os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema v2 w2
      (fun _ => False))
    (hz : DZ mc stBid)
    (hza : v1 "zalloc" = some (.fnPtr "zcalloc")) (hopv : v1 "opaque" = some op1)
    (n : Nat) (hn : n ≤ 16) (hws : v2 "w_size" = some (.int .u32 (BitVec.ofNat 32 (2 ^ n))))
    (K : ContPost) (hop1 : op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff)
    (hK : ∀ (m' m'' : Mem) (wv : Val), DZ m'' stBid →
      SymHeap2 prog.tags m' os m'' os sb soff zStreamSchema v1 [] stBid 0 internalStateSchema
        (v2.set "prev" wv) ["prev"] (fun _ => False) →
      (wv = .null ∧ LocalEffect mc m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)) ∨
      (∃ b blk, wv = .ptr b 0 ∧ mc.blocks b = none ∧ mc.nextBlock ≤ b ∧ m'.blocks b = some blk ∧
        blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = 2 * 2 ^ n ∧ blk.align = 16 ∧
        blk.baseAddr.toNat % 16 = 0 ∧
        LocalEffect mc m' os os [] (fun _ => False) (fun x => x = b) (fun _ => False) ∧
        (∀ i, blk.bytes i = .undef)) →
      K.normal { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := m'', os := os }) :
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32) K
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mc, os := os }
      (((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 1).take 1) := by
  let fzca : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcallocCallSpec h.base
  let fms : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memsetSpec h.prog_fns_memset (zlibExt_memset_iff_dw userExt)
  have hsym_r : (deflateResetSpec h userExt).spec.sym = "deflateReset" := (deflateResetSpec h userExt).sym_eq
  have hsym_e : (deflateEndPartialSpec h userExt).spec.sym = "deflateEnd" := (deflateEndPartialSpec h userExt).sym_eq
  have hctr_ms : (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "memset" =
      some fms.toCallContract := by
    dsimp only [deflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_r]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_e]; decide),
      ← (show fms.sym = "memset" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zca : (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "zcalloc" =
      some fzca.toCallContract := by
    dsimp only [deflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_r]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_e]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fms.sym; rw [show fms.sym = "memset" from rfl]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ "zcfree"; decide),
      ← (show fzca.sym = "zcalloc" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  simp only [di2Regs3]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  wr_arrow sh.s2
  rw [vcExprR_cast_mk, vcExprR_call_mk]
  unfold vcExprR; unfold vcExprR; unfold vcExprR
  rw [vcExprR_arrow_paren]
  rd_arrow sh.s1 , hza
  dsimp only [CTy.decay, CTy.unqual]
  change match (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "zcalloc" with
    | none => False | some spec => _
  rw [hctr_zca]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  rd_arrow sh.s1 , hopv
  vc_steps
  rd_arrow sh.s2 , hws
  vc_steps
  have hszP : sizeofTy prog.tags (.typedef "Pos" (.typedef "ush" (.int .u16))) = 2 := by
    rw [← sizeofTy_unqual]; simp [CTy.unqual]; rfl
  rw [hszP]
  have hco_zca : Sem.coerceCallArgs mc fzca.paramTys fzca.variadic
      [(op1, .ptr .void), (.int .u32 (BitVec.ofNat 32 (2 ^ n)), .int .u32),
        (.int .u64 (BitVec.ofNat IntKind.u64.bits 2), .int .u64)] =
      some [op1, .int .u32 (BitVec.ofNat 32 (2 ^ n)), .int .u32 2] := by
    have hp : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
    have hv : fzca.variadic = false := rfl
    rw [hp, hv]
    rcases hop1 with rfl | ⟨ob, ooff, rfl⟩ <;>
      (simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
        IntKind.bits]; (have hn' := hn; generalize n = k at hn' ⊢; revert k; decide))
  erw [hco_zca]; dsimp only
  refine ⟨⟨op1, _, 2, rfl, hop1⟩, ?_⟩
  rintro rv_ca m_ca os_ca ⟨hos_ca, hca_post⟩; subst os_ca
  rcases hca_post with ⟨rfl, hro_ca, hblks_ca⟩ |
    ⟨wbid, wblk, rfl, hw_none, hw_ge, hnext_ca, hw_some, hw_k, hw_p, hw_sz, hw_al, hw_ba16, hw_un, _, hoth_ca⟩
  · refine vcCast_of_pure (rv := .null) (by cast_tac) ?_
    have sh' := SymHeap2.init (os := os) sh.hne (sh.s1.congr_blocks (hblks_ca sb))
      (sh.s2.congr_blocks (hblks_ca stBid))
    eq2z sh' , "prev" , (hz.congr (hblks_ca stBid))
    intro m'' sh'' hz''
    dsimp only at sh''
    exact hK m_ca m'' .null hz'' sh'' (Or.inl ⟨rfl, LocalEffect.of_roExt hro_ca⟩)
  · refine vcCast_of_pure (rv := .ptr wbid 0) (by cast_tac) ?_
    obtain ⟨sblk, hsblk, _⟩ := sh.s1.cell
    obtain ⟨tblk, htblk, _⟩ := sh.s2.cell
    have hne_sb : sb ≠ wbid := fun e => by subst e; rw [hw_none] at hsblk; cases hsblk
    have hne_st : stBid ≠ wbid := fun e => by subst e; rw [hw_none] at htblk; cases htblk
    have sh' := SymHeap2.init (os := os) sh.hne (sh.s1.congr_blocks (hoth_ca sb hne_sb))
      (sh.s2.congr_blocks (hoth_ca stBid hne_st))
    have hsz' : wblk.size = 2 * 2 ^ n := by
      rw [hw_sz]
      have hn' := hn
      generalize n = k at hn' ⊢; revert k; decide
    have heff_ca : LocalEffect mc m_ca os os [] (fun _ => False) (fun x => x = wbid) (fun _ => False) :=
      ⟨by rw [hnext_ca]; exact Nat.le_succ_of_le hw_ge, rfl,
        fun b _ _ _ _ => hoth_ca b (by intro heq; subst heq; simp [hw_none] at *),
        (fun _ _ _ htm _ => by rcases htm with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
        fun _ h => False.elim h,
        fun b blk hn' hs => by
          by_cases hbq : b = wbid
          · subst hbq; rw [hw_some] at hs; cases hs
            exact ⟨hw_ge, m_ca.lt_nextBlock_of_some hw_some, Or.inr ⟨rfl, hw_k, hw_p⟩⟩
          · rw [hoth_ca b hbq, hn'] at hs; cases hs⟩
    eq2z sh' , "prev" , (hz.congr (hoth_ca stBid hne_st))
    intro m'' sh'' hz''
    dsimp only at sh''
    exact hK m_ca m'' (.ptr wbid 0) hz'' sh'' (Or.inr ⟨wbid, wblk, rfl, hw_none, hw_ge, hw_some, hw_k, hw_p, hsz',
      hw_al, hw_ba16, heff_ca, hw_un⟩)

/-- `s->head = (Posf *)ZALLOC(strm, s->hash_size, sizeof(Pos));` -/
theorem d4_head {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (mI mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (me ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (op1 : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (v1 v2 : FieldVals) (w1 w2 : List String)
    (sh : SymHeap2 prog.tags mI os mc os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema v2 w2
      (fun _ => False))
    (hz : DZ mc stBid)
    (hza : v1 "zalloc" = some (.fnPtr "zcalloc")) (hopv : v1 "opaque" = some op1)
    (n : Nat) (hn : n ≤ 16) (hws : v2 "hash_size" = some (.int .u32 (BitVec.ofNat 32 (2 ^ n))))
    (K : ContPost) (hop1 : op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff)
    (hK : ∀ (m' m'' : Mem) (wv : Val), DZ m'' stBid →
      SymHeap2 prog.tags m' os m'' os sb soff zStreamSchema v1 [] stBid 0 internalStateSchema
        (v2.set "head" wv) ["head"] (fun _ => False) →
      (wv = .null ∧ LocalEffect mc m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)) ∨
      (∃ b blk, wv = .ptr b 0 ∧ mc.blocks b = none ∧ mc.nextBlock ≤ b ∧ m'.blocks b = some blk ∧
        blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = 2 * 2 ^ n ∧ blk.align = 16 ∧
        blk.baseAddr.toNat % 16 = 0 ∧
        LocalEffect mc m' os os [] (fun _ => False) (fun x => x = b) (fun _ => False) ∧
        (∀ i, blk.bytes i = .undef)) →
      K.normal { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := m'', os := os }) :
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32) K
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mc, os := os }
      ((((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 1).drop 1).take 1) := by
  let fzca : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcallocCallSpec h.base
  let fms : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memsetSpec h.prog_fns_memset (zlibExt_memset_iff_dw userExt)
  have hsym_r : (deflateResetSpec h userExt).spec.sym = "deflateReset" := (deflateResetSpec h userExt).sym_eq
  have hsym_e : (deflateEndPartialSpec h userExt).spec.sym = "deflateEnd" := (deflateEndPartialSpec h userExt).sym_eq
  have hctr_ms : (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "memset" =
      some fms.toCallContract := by
    dsimp only [deflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_r]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_e]; decide),
      ← (show fms.sym = "memset" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zca : (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "zcalloc" =
      some fzca.toCallContract := by
    dsimp only [deflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_r]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_e]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fms.sym; rw [show fms.sym = "memset" from rfl]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ "zcfree"; decide),
      ← (show fzca.sym = "zcalloc" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  simp only [di2Regs3]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  wr_arrow sh.s2
  rw [vcExprR_cast_mk, vcExprR_call_mk]
  unfold vcExprR; unfold vcExprR; unfold vcExprR
  rw [vcExprR_arrow_paren]
  rd_arrow sh.s1 , hza
  dsimp only [CTy.decay, CTy.unqual]
  change match (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "zcalloc" with
    | none => False | some spec => _
  rw [hctr_zca]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  rd_arrow sh.s1 , hopv
  vc_steps
  rd_arrow sh.s2 , hws
  vc_steps
  have hszP : sizeofTy prog.tags (.typedef "Pos" (.typedef "ush" (.int .u16))) = 2 := by
    rw [← sizeofTy_unqual]; simp [CTy.unqual]; rfl
  rw [hszP]
  have hco_zca : Sem.coerceCallArgs mc fzca.paramTys fzca.variadic
      [(op1, .ptr .void), (.int .u32 (BitVec.ofNat 32 (2 ^ n)), .int .u32),
        (.int .u64 (BitVec.ofNat IntKind.u64.bits 2), .int .u64)] =
      some [op1, .int .u32 (BitVec.ofNat 32 (2 ^ n)), .int .u32 2] := by
    have hp : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
    have hv : fzca.variadic = false := rfl
    rw [hp, hv]
    rcases hop1 with rfl | ⟨ob, ooff, rfl⟩ <;>
      (simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
        IntKind.bits]; (have hn' := hn; generalize n = k at hn' ⊢; revert k; decide))
  erw [hco_zca]; dsimp only
  refine ⟨⟨op1, _, 2, rfl, hop1⟩, ?_⟩
  rintro rv_ca m_ca os_ca ⟨hos_ca, hca_post⟩; subst os_ca
  rcases hca_post with ⟨rfl, hro_ca, hblks_ca⟩ |
    ⟨wbid, wblk, rfl, hw_none, hw_ge, hnext_ca, hw_some, hw_k, hw_p, hw_sz, hw_al, hw_ba16, hw_un, _, hoth_ca⟩
  · refine vcCast_of_pure (rv := .null) (by cast_tac) ?_
    have sh' := SymHeap2.init (os := os) sh.hne (sh.s1.congr_blocks (hblks_ca sb))
      (sh.s2.congr_blocks (hblks_ca stBid))
    eq2z sh' , "head" , (hz.congr (hblks_ca stBid))
    intro m'' sh'' hz''
    dsimp only at sh''
    exact hK m_ca m'' .null hz'' sh'' (Or.inl ⟨rfl, LocalEffect.of_roExt hro_ca⟩)
  · refine vcCast_of_pure (rv := .ptr wbid 0) (by cast_tac) ?_
    obtain ⟨sblk, hsblk, _⟩ := sh.s1.cell
    obtain ⟨tblk, htblk, _⟩ := sh.s2.cell
    have hne_sb : sb ≠ wbid := fun e => by subst e; rw [hw_none] at hsblk; cases hsblk
    have hne_st : stBid ≠ wbid := fun e => by subst e; rw [hw_none] at htblk; cases htblk
    have sh' := SymHeap2.init (os := os) sh.hne (sh.s1.congr_blocks (hoth_ca sb hne_sb))
      (sh.s2.congr_blocks (hoth_ca stBid hne_st))
    have hsz' : wblk.size = 2 * 2 ^ n := by
      rw [hw_sz]
      have hn' := hn
      generalize n = k at hn' ⊢; revert k; decide
    have heff_ca : LocalEffect mc m_ca os os [] (fun _ => False) (fun x => x = wbid) (fun _ => False) :=
      ⟨by rw [hnext_ca]; exact Nat.le_succ_of_le hw_ge, rfl,
        fun b _ _ _ _ => hoth_ca b (by intro heq; subst heq; simp [hw_none] at *),
        (fun _ _ _ htm _ => by rcases htm with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
        fun _ h => False.elim h,
        fun b blk hn' hs => by
          by_cases hbq : b = wbid
          · subst hbq; rw [hw_some] at hs; cases hs
            exact ⟨hw_ge, m_ca.lt_nextBlock_of_some hw_some, Or.inr ⟨rfl, hw_k, hw_p⟩⟩
          · rw [hoth_ca b hbq, hn'] at hs; cases hs⟩
    eq2z sh' , "head" , (hz.congr (hoth_ca stBid hne_st))
    intro m'' sh'' hz''
    dsimp only at sh''
    exact hK m_ca m'' (.ptr wbid 0) hz'' sh'' (Or.inr ⟨wbid, wblk, rfl, hw_none, hw_ge, hw_some, hw_k, hw_p, hsz',
      hw_al, hw_ba16, heff_ca, hw_un⟩)

end Zlib.Proof
