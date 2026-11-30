import Zlib.Proof.Deflate.Init.Init2Seg1

/-!
# `deflateInit2_` segment 1b (`Zlib.Proof.DeflateInit2Seg1b`): `strm->msg = Z_NULL` and the
`zalloc` / `zfree` defaulting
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

local macro "symheap_write_null1 " sh:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  try (unfold vcExprR; dsimp only)
  first
  | refine SymHeap1.vc_assign_eq_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  | refine SymHeap2.vc_assign_eq1_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro _ $sh))

set_option hygiene false in
local macro "symheap_arrow_rhs1 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  first
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap2.vc_assign_eq1_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))


/-- `z_stream` values after the defaulting of `zalloc` / `zfree`. -/
def di2Vals2 (zf op1 : Val) : FieldVals :=
  (((FieldVals.empty.set "zalloc" (.fnPtr "zcalloc")).set "zfree" zf).set "msg" .null).set "opaque" op1

/-- Named hypothesis (segments 1c–5): the rest of the body after `zalloc` / `zfree` defaulting. -/
def DI2Tail2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m1 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat) (op1 : Val),
    LibGlobalsOk prog gEnv m0 os0 m os →
    m.strlenAt vb voff = some vlen →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    (m0.blocks sb).isNone = true → sb ≠ os0.errnoBlk →
    (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) →
    SymHeap1 prog.tags m os m1 os sb soff zStreamSchema (di2Vals2 (.fnPtr "zcfree") op1)
      ["zfree", "opaque", "zalloc", "msg"] (fun _ => False) →
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss])
      { regs := di2Regs1 sb soff lv me wb ml st ss vb voff, stack := [], mem := m1, os := os }
      ((di2Stmts.drop 5).drop 3)

theorem di2Tail_of_tail2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (ht2 : DI2Tail2 h userExt) :
    DI2Tail h userExt := by
  intro m os sb soff lv me wb ml st ss vb voff vlen hlib hvstr htc hm0_sb hsb_ne ⟨za0, hza0, hza0_ok⟩
    ⟨zf0, hzf0, hzf0_ok⟩
  rw [(List.take_append_drop 3 (di2Stmts.drop 5)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ op1 m1, (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) ∧
      SymHeap1 prog.tags m os m1 os sb soff zStreamSchema (di2Vals2 (.fnPtr "zcfree") op1)
        ["zfree", "opaque", "zalloc", "msg"] (fun _ => False) ∧
      s' = { regs := di2Regs1 sb soff lv me wb ml st ss vb voff, stack := [], mem := m1, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨op1, m1, hop1, sh1, rfl⟩
    exact ht2 m m1 os sb soff lv me wb ml st ss vb voff vlen op1 hlib hvstr htc hm0_sb hsb_ne hop1 sh1
  obtain ⟨b_mv, blk_mv, hstat, _⟩ := h.deflateInit2_statics_prop
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  rw [hstat, h.globalEnv_eq]
  simp only [di2Regs1]
  have hok_s := zStreamLayoutOK_of_init h
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hza_rv := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hza0
  have hzf_rv := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hzf0
  have sh0 := ((SymHeap1.init (os := os) (typedCell_to_structAt_zStream h htc)).withField
    (fld := "zalloc") (by zlib_schema_field_tac) hza_rv).withField
    (fld := "zfree") (by zlib_schema_field_tac) hzf_rv
  -- `strm->msg = Z_NULL;`
  (try vc_unfold_to_loop); symheap_write; vc_steps
  symheap_write_null1 sh0 , "msg" , ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩
  have hgz_zca : gEnv.lookup "zcalloc" = none := h.base.gEnv_lookup_none "zcalloc" (by decide)
  have hec_zca : Sem.enumConst? prog.tags "zcalloc" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  have hgz_zcf : gEnv.lookup "zcfree" = none := h.base.gEnv_lookup_none "zcfree" (by decide)
  have hec_zcf : Sem.enumConst? prog.tags "zcfree" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  let P_za : SymState → Prop := fun s' =>
    s'.stack = [] ∧ s'.os = os ∧
    s'.regs = di2Regs1 sb soff lv me wb ml st ss vb voff ∧
    ∃ op1, (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) ∧
      SymHeap1 prog.tags m os s'.mem os sb soff zStreamSchema
        ((((FieldVals.empty.set "zalloc" (.fnPtr "zcalloc")).set "zfree" zf0).set
          "msg" .null).set "opaque" op1)
        ["opaque", "zalloc", "msg"] (fun _ => False)
  refine vcStmtListGen_if_join P_za ?_ ?_
  · rw [vcExprR_binary_mk]; symheap_read; vc_steps
    rcases hza0_ok with rfl | ⟨rfl, op0, hop0, hop0_ok⟩
    · -- `zalloc == null`
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      try dsimp only [kJoinOf]
      (try vc_unfold_to_loop); symheap_write; rw [vcExprR_var_mk]
      simp only [RegEnv.lookup_cons, RegEnv.lookup_nil, string_beq_eq_decide, String.reduceEq, decide_false,
        Bool.false_eq_true, ↓reduceIte, vcVarCont_none, List.lookup,
        hgz_zca, hec_zca, h.prog_fnProtos_zcalloc]
      symheap_arrow_rhs1 sh0 , "zalloc" ,
        ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
          [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩ ,
        (.fnPtr "zcalloc")
      (try vc_unfold_to_loop); symheap_write; vc_steps
      symheap_write_null1 sh0 , "opaque" , ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩
      try dsimp only [SymState.exitBlock]
      refine ⟨rfl, rfl, rfl, .null, Or.inl rfl, sh0.congr_vals (by
        intro f v _ hv; simp only [FieldVals.set] at hv ⊢
        by_cases h1 : f.name = "opaque"; · simp [h1] at hv ⊢; exact hv
        by_cases h2 : f.name = "msg"; · simp [h2] at hv ⊢; exact hv
        by_cases h3 : f.name = "zfree"; · simp [h3] at hv ⊢; exact hv
        by_cases h4 : f.name = "zalloc"; · simp [h4] at hv ⊢; exact hv
        simp [h1, h2, h3, h4, FieldVals.empty] at hv)⟩
    · -- `zalloc == .fnPtr "zcalloc"`, `opaque == op0`
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      have hop0_rv := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac)
        ((sh0.readField?_unchanged hcomp_s rfl (by decide)).trans
          hop0)
      have sh0_op := sh0.withField (fld := "opaque") (by zlib_schema_field_tac) hop0_rv
      refine ⟨rfl, rfl, rfl, op0, hop0_ok, (sh0_op.congr_vals (by
        intro f v _ hv; simp only [FieldVals.set] at hv ⊢
        by_cases h1 : f.name = "opaque"; · simp [h1] at hv ⊢; exact hv
        by_cases h2 : f.name = "msg"; · simp [h2] at hv ⊢; exact hv
        by_cases h3 : f.name = "zfree"; · simp [h3] at hv ⊢; exact hv
        by_cases h4 : f.name = "zalloc"; · simp [h4] at hv ⊢; exact hv
        simp [h1, h2, h3, h4, FieldVals.empty] at hv)).widen_written
        (w2 := ["opaque", "zalloc", "msg"]) (fun _ hk => by simp at hk ⊢; exact Or.inr (Or.inr hk))⟩
  · -- 5. `if (strm->zfree == (free_func)0) strm->zfree = zcfree;`
    rintro ⟨regs_za, stk_za, m_za, os_za⟩ ⟨hstk_za, hos_za, hregs_za, op1, hop1_ok, sh_za⟩
    dsimp only at hstk_za hos_za hregs_za sh_za
    subst regs_za stk_za os_za
    simp only [di2Regs1]
    let P_zf : SymState → Prop := fun s' =>
      s'.stack = [] ∧ s'.os = os ∧
      s'.regs = di2Regs1 sb soff lv me wb ml st ss vb voff ∧
      SymHeap1 prog.tags m os s'.mem os sb soff zStreamSchema
        ((((FieldVals.empty.set "zalloc" (.fnPtr "zcalloc")).set "zfree" (.fnPtr "zcfree")).set
          "msg" .null).set "opaque" op1)
        ["zfree", "opaque", "zalloc", "msg"] (fun _ => False)
    refine vcStmtListGen_if_join P_zf ?_ ?_
    · rw [vcExprR_binary_mk]; symheap_read; vc_steps
      rcases hzf0_ok with rfl | rfl
      · refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        try dsimp only [kJoinOf]
        (try vc_unfold_to_loop); symheap_write; rw [vcExprR_var_mk]
        simp only [RegEnv.lookup_cons, RegEnv.lookup_nil, string_beq_eq_decide, String.reduceEq, decide_false,
          Bool.false_eq_true, ↓reduceIte, vcVarCont_none, List.lookup,
          hgz_zcf, hec_zcf, h.prog_fnProtos_zcfree]
        symheap_arrow_rhs1 sh_za , "zfree" ,
          ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
            [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩ ,
          (.fnPtr "zcfree")
        refine ⟨rfl, rfl, rfl, sh_za.congr_vals (by
          intro f v _ hv; simp only [FieldVals.set] at hv ⊢
          by_cases h1 : f.name = "zfree"; · simp [h1] at hv ⊢; exact hv
          by_cases h2 : f.name = "opaque"; · simp [h2] at hv ⊢; exact hv
          by_cases h3 : f.name = "msg"; · simp [h3] at hv ⊢; exact hv
          by_cases h4 : f.name = "zalloc"; · simp [h4] at hv ⊢; exact hv
          simp [h1, h2, h3, h4, FieldVals.empty] at hv)⟩
      · refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
        refine ⟨rfl, rfl, rfl, sh_za.widen_written (w2 := ["zfree", "opaque", "zalloc", "msg"])
          (fun _ hk => .tail _ hk)⟩
    · rintro ⟨regs_zf, stk_zf, m_zf, os_zf⟩ ⟨hstk_zf, hos_zf, hregs_zf, sh_zf⟩
      dsimp only at hstk_zf hos_zf hregs_zf sh_zf
      subst regs_zf stk_zf os_zf
      rw [vcStmtListGen_nil_mk]
      exact ⟨op1, m_zf, hop1_ok, sh_zf, rfl⟩

end Zlib.Proof
