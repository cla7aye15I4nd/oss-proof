import Zlib.Proof.Gzread.Load.VCTop

/-! # `gz_load` loop body, up to the `read` call (`Zlib.Proof.GzreadLoadVC2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_u32_cmp_gr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .gt ∨ op = .lt) {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .u32 a) (.int .u32) (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ⟨trivial, hk⟩

theorem gz_load_clamp_spec (a : BitVec 32) :
    (if Sem.cmpOrd .gt (a.toNat : Int) ((BitVec.ofNat 32 (2 ^ 30)).toNat : Int) = true
      then BitVec.ofNat 32 (2 ^ 30) else a).toNat = min a.toNat (2 ^ 30) := by
  have ha := a.isLt
  have h30 : (BitVec.ofNat 32 (2 ^ 30)).toNat = 2 ^ 30 := rfl
  split
  · rename_i hc; simp [Sem.cmpOrd, h30] at hc; rw [h30]; omega
  · rename_i hc; simp [Sem.cmpOrd, h30] at hc; omega

theorem readPost_rv_int {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hp : ReadPost m os args rv m' os') : ∃ v : BitVec 64, rv = .int .i64 v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hres⟩ := hp
  rcases hres with ⟨hrv, _⟩ | ⟨k, _, _, _, _, hrv, _⟩
  · exact ⟨_, hrv⟩
  · exact ⟨_, hrv⟩

/-- `state->fld` read from raw `readVal` facts (no `StructAt` needed). -/
theorem vcExprR_arrow_gzState_raw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {b : BlockId}
    {fd : FieldDesc} {v : Val} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hnmv : x ∉ mv) (hf : gzStateSchema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true) (hblk : (m.blocks b).isSome = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b)
    (hrd : Sem.readVal prog.tags m b (Int64.ofInt (Int64.toInt 0 + fd.off)) fd.ty = some v)
    (hk : K v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.arrow (.var x) fld) K := by
  unfold vcExprR; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]; rw [fieldLayout?_gzStateAnon_of_field h hf]
  dsimp only
  unfold vcReadHeapPlace
  split
  · rename_i heq; unfold isNonAggRvalTy at hnonAgg; simp only [heq] at hnonAgg; cases hnonAgg
  refine ⟨hnonAgg, Option.isSome_iff_exists.mp hblk, fun p hp => Or.inl (hmh p hp), ?_⟩
  rw [hrd]; exact hk

/-- Registers inside the loop. -/
abbrev gzLoadRegsL (gz : BlockId) (bufPtr : Val) (len : BitVec 32) (hb : BlockId) (hoff : Int64)
    (g r : Val) : RegEnv :=
  ("max", .int .u32 (BitVec.ofNat 32 (2 ^ 30)), .int .u32) :: ("get", g, .int .u32) ::
    ("ret", r, .int .i32) :: gzLoadRegs0 gz bufPtr len hb hoff

/-- The statements of the loop body block. -/
def gzLoadLoopBody (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  match ((gzLoadBodyList inv meas).drop 5).head? with
  | some (.doWhileLoop (.block l) _ _ _) => l
  | _ => []

/-- Segment 2 (both modes): `get = len - *have; if (get > max) get = max; ret = (int)read(...)`. -/
theorem gzLoad_body_read {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost}
    {mc : Mem} {osc : OSState} {gz bb : BlockId} {bo : Nat} {len hv : BitVec 32} {hb : BlockId} {hoff : Int64}
    {g r : Val} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hhv : Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv)) (hhb : (mc.blocks hb).isSome = true)
    {fdv : BitVec 32} {bblk : Block} {c : CallContract}
    (hfd : Sem.readVal prog.tags mc gz (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) = some (.int .i32 fdv))
    (hgzb : (mc.blocks gz).isSome = true) (hbblk : mc.blocks bb = some bblk) (hbsz : bo + len.toNat ≤ bblk.size)
    (hhvle : hv.toNat ≤ len.toNat)
    (hc : contracts "read" = some c) (hsym : c.sym = "read") (hret : c.retTy = .int .i64)
    (hpt : c.paramTys = [.int .i32, .ptr .void, .int .u64]) (hva : c.variadic = false)
    (hpre_c : ∀ gv : BitVec 32, gv.toNat ≤ (len - hv).toNat →
      c.pre mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))])
    (hpost : c.post = ReadPost)
    (H : ∀ gv : BitVec 32, gv.toNat = min (len - hv).toNat (2 ^ 30) → ∀ (v : BitVec 64) (m' : Mem) (os' : OSState),
      ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
        (.int .i64 v) m' os' →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv) (.int .i32 (BitVec.ofInt 32 v.toInt)),
          stack := [], mem := m', os := os' }
        ((gzLoadLoopBody inv meas).drop 3)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r, stack := [], mem := mc, os := osc }
      (gzLoadLoopBody inv meas) := by
  simp only [gzLoadLoopBody, gzLoadBodyList, gzLoadCfg, gzreadTU_fn_gz_load, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop, List.head?, List.contains, List.elem, List.any, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  -- `get = len - *have;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  unfold vcExprR; unfold vcExprR
  dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcExprR; unfold vcExprR
  dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  unfold vcReadDerefPlace
  dsimp only [CTy.unqual]
  refine ⟨rfl, Option.isSome_iff_exists.mp hhb, fun _ hp => (by cases hp), ?_⟩
  rw [hhv]
  refine vcBinary_u32_sub_gr ?_
  dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨by decide, rfl, rfl, vcCast_u32 ⟨vst_int _, vcBindVal_u32 fun v1 hv1 => ?_⟩⟩
  subst hv1
  -- `if (get > max) get = max;`
  let J : SymState → Prop := fun s' => ∃ gv : BitVec 32, gv.toNat = min (len - hv).toNat (2 ^ 30) ∧
    s' = { regs := gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv) r, stack := [], mem := mc, os := osc }
  refine vcStmtListGen_split1 J (by intro _; rfl) (by intro _; rfl) ?_ ?_
  · rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay]
    refine vcBinary_u32_cmp_gr (Or.inl rfl) ?_
    have hcl := gz_load_clamp_spec (len - hv)
    by_cases hc : Sem.cmpOrd .gt ((len - hv).toNat : Int) ((BitVec.ofNat 32 (2 ^ 30)).toNat : Int) = true
    · simp only [hc, ↓reduceIte] at hcl ⊢
      refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcStmtGen_expr_mk]
      unfold vcExprDiscard
      dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      unfold vcExprR
      dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
      dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte, CTy.decay]
      refine ⟨by decide, rfl, rfl, vcCast_u32 ⟨vst_int _, vcBindVal_u32 fun v2 hv2 => ?_⟩⟩
      subst hv2
      exact ⟨_, hcl, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
      refine vcBranch_int_eq_zero rfl ?_
      exact ⟨_, hcl, rfl⟩
  rintro _ ⟨gv, hgv, rfl⟩
  -- `ret = (int)read(state->fd, buf + *have, get);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  unfold vcExprR; unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_read ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  unfold vcCallArgs
  refine vcExprR_arrow_gzState_raw h rfl (by simp) (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _) rfl hgzb
    (fun _ hp => by cases hp) hfd ?_
  unfold vcCallArgs
  rw [vcExprR_binary_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcExprR; unfold vcExprR
  dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  unfold vcReadDerefPlace
  dsimp only [CTy.unqual]
  refine ⟨rfl, Option.isSome_iff_exists.mp hhb, fun _ hp => (by cases hp), ?_⟩
  rw [hhv]
  refine vcBinary_ptr_add_u8_u32_gr hbblk (by omega) ?_
  unfold vcCallArgs
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [coerceCallArgs_read]
  dsimp only
  refine ⟨hpre_c gv (by omega), fun rv m' os' hpo => ?_⟩
  rw [hpost] at hpo
  obtain ⟨v, rfl⟩ := readPost_rv_int hpo
  refine vcCast_int rfl ?_
  simp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte]
  dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨by decide, rfl, rfl, vcCast_i32 ⟨vst_int _, fun v3 hv3 => ?_⟩⟩
  subst hv3
  exact H gv hgv v m' os' hpo

end Zlib.Proof
