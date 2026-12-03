import Zlib.Proof.Gzlib.Open
import VCGen.StringLiteral

/-! # Public `gzlib` API Safety Proofs & `frozenGzlibSpecs` (`Zlib.Proof.Gzlib`) -/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

private theorem gzdopen_strLit_fmt_ok {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid) (base : UInt64) :
    Libc.printfFmtOk (allocAt m bid hle ("<fd:%d>".utf8ByteSize + 1) 1 .ro .global base (fun i => .byte (("<fd:%d>".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)) bid 0 :=
  allocAt_strLit_printfFmtOk hle base "<fd:%d>" (by decide) (by decide) (by decide)

private theorem k_congr_u64 {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {a b : BitVec 64} (heq : a = b) (hk : K (.int .u64 b) (.int .u64) s mv mh) :
    K (.int .u64 a) (.int .u64) s mv mh := heq ▸ hk

private theorem vcExprR_gzdopen_sz {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    (hsz_i32 : sizeofTy prog.tags (.int .i32) = 4)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u64 (BitVec.ofNat 64 19)) (.int .u64) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh
      (.binary .add (.lit 7) (.binary .mul (.lit 3) (.sizeOfTy (.int .i32)))) K := by
  cases s
  have hua_iu : IntKind.i32.usualArith IntKind.u64 = .u64 := rfl
  rw [vcExprR_binary_mk, vcExprR_lit_mk]
  unfold vcExprR; unfold vcExprR; unfold vcExprR; rw [hsz_i32]
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua_iu, hua_iu]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact k_congr_u64 (by decide) hk

private theorem castVal_i32_eq (m : Mem) (r : BitVec 32) :
    Sem.castVal m (.int .i32) (.int .i32 r) = some (.int .i32 r) :=
  (vst_int (k := .i32) r).castVal_self m

private theorem castVal_typedef_i64_eq (m : Mem) (nm : String) (r : BitVec 64) :
    Sem.castVal m (.typedef nm (.int .i64)) (.int .i64 r) = some (.int .i64 r) :=
  ValScalarTyped.castVal_self m (ty := .typedef nm (.int .i64)) (@Exists.intro (BitVec IntKind.i64.bits) _ r rfl)

private theorem vcBinary_i32_lt_zero {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {fd : BitVec IntKind.i32.bits} {T F : Prop}
    (hpos : fd.toInt < 0 → T) (hneg : ¬ fd.toInt < 0 → F) :
    vcBinary cfg tags m .lt (.int .i32 fd) (CTy.int .i32).decay (Sem.ofIntCast .i32 0) (.int .i32)
      (fun v _ => vcBranch v T F) := by
  dsimp only [IntKind.bits] at fd
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt, show (BitVec.ofInt 32 0).toInt = 0 by decide]
  refine ⟨trivial, ?_⟩
  by_cases h : fd.toInt < 0
  · simp only [Sem.cmpOrd, h, decide_true, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (hpos h)
  · simp only [Sem.cmpOrd, h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact vcBranch_int_eq_zero rfl (hneg h)

private theorem vcBinary_u32_lit0_ne {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {sz : Nat} (hsz : (BitVec.ofNat 32 sz).toNat = sz) {t1 : CTy} (ht1 : t1.intKind? = some .u32) {T F : Prop}
    (hne : sz ≠ 0 → T) (heq : sz = 0 → F) :
    vcBinary cfg tags m .ne (.int .u32 (BitVec.ofNat 32 sz)) t1 (Sem.ofIntCast .i32 0) (.int .i32)
      (fun v _ => vcBranch v T F) := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, hsz, show (BitVec.ofInt 32 0).toInt = 0 by decide, show (BitVec.ofInt 32 0).toNat = 0 by decide]
  refine ⟨trivial, ?_⟩
  by_cases hc : sz = 0
  · subst hc; simp only [Sem.cmpOrd, bne_self_eq_false, Bool.false_eq_true, decide_false, ↓reduceIte]; exact vcBranch_int_eq_zero rfl (heq rfl)
  · have hne_i : ((sz : Int) != ((0 : Nat) : Int)) = true := bne_iff_ne.mpr (by omega)
    simp only [Sem.cmpOrd, hne_i, decide_true, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (hne hc)

private theorem vcBranch_cmpOrd_u32_lt {a b : Nat} {T F : Prop}
    (hlt : a < b → T) (hge : ¬ a < b → F) :
    vcBranch (.int .i32 (if Sem.cmpOrd .lt (a : Int) (b : Int) = true then 1 else 0)) T F := by
  dsimp only [Sem.cmpOrd]
  by_cases h : a < b
  · have hi : (a : Int) < (b : Int) := Int.ofNat_lt.mpr h
    simp only [hi, decide_true, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (hlt h)
  · have hi : ¬ ((a : Int) < (b : Int)) := fun hc => h (Int.ofNat_lt.mp hc)
    simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]; exact vcBranch_int_eq_zero rfl (hge h)

private theorem vcBranch_cmpOrd_i64_lt_zero {ov : BitVec 64} {lret : Int64} (hlr : ov.toInt = lret.toInt) {T F : Prop}
    (hlt : lret.toInt < 0 → T) (hge : ¬ lret.toInt < 0 → F) :
    vcBranch (.int .i32 (if Sem.cmpOrd .lt ov.toInt (BitVec.ofInt IntKind.i32.bits 0).toInt = true then 1 else 0)) T F := by
  have h0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := by decide
  rw [hlr, h0]
  by_cases h : lret.toInt < 0
  · simp only [Sem.cmpOrd, h, decide_true, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (hlt h)
  · simp only [Sem.cmpOrd, h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact vcBranch_int_eq_zero rfl (hge h)

theorem gzdopen_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzdopen_contract := by
  let Pre : Mem → OSState → List Val → Prop := fun m os args => LibGlobalsOk prog gEnv m0 os0 m os ∧ (∀ sb, os.strerrorBlk = some sb → (m.blocks sb).isSome = true) ∧
    ∃ fd md, args = [.int .i32 fd, md] ∧ OptCString m md ∧ DisjointFrom md (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)
  let Post : Mem → OSState → List Val → Val → Mem → OSState → Prop := fun m os _ ret m' os' => os'.strerrorBlk = os.strerrorBlk ∧
    ((ret = .null ∧ OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False)) ∨
     (∃ gw : GzWitness, ∃ alloced, ret = .ptr gw.gzBid 0 ∧ (∀ b ∈ gw.ownedList, (m.blocks b).isNone = true) ∧ GzStateInv prog.tags gEnv m' gw ∧
        OSLocalEffect m m' os os' [] (fun _ => False) alloced (fun _ => False) ∧ (∀ b, alloced b → b ∈ gw.ownedList) ∧
        gw.stream? = none ∧ gw.in? = none))
  let specs : SpecEnv prog zlibPointerConfig (zlibExt userExt) := SpecEnv.insert (gzlibLibcSpecEnv h userExt) (gz_openSpec h userExt).spec
  have hlu_open : specs.toContracts "gz_open" = some (gz_openSpec h userExt).spec.toCallContract := by
    have h1 : specs "gz_open" = some (gz_openSpec h userExt).spec := (gz_openSpec h userExt).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hlu_libc : ∀ sym, sym ≠ "gz_open" → specs.toContracts sym = (gzlibLibcSpecEnv h userExt).toContracts sym := fun sym hne => by
    have h1 : specs sym = gzlibLibcSpecEnv h userExt sym := by dsimp only [specs]; exact SpecEnv.insert_ne _ _ (by rw [(gz_openSpec h userExt).sym_eq]; exact hne)
    simp [SpecEnv.toContracts, h1]
  have hsz_i32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  have hvc : vcFn prog zlibPointerConfig specs gzlibTU_fn_gzdopen (annotateCStmt {} gzlibTU_fn_gzdopen.body) Pre Post := by
    rw [vcFn_nonVoid (ty := .typedef "gzFile" (.ptr (.structTy "gzFile_s"))) rfl rfl rfl]
    rintro m os _ _ _ ⟨hlib, hstr_some, fd, md, rfl, hmd, hmdd⟩
    change vcStmt prog zlibPointerConfig specs (prog.fnStatics "gzdopen" ++ prog.globalEnv) _ (fnEntryPost gzlibTU_fn_gzdopen Post m os [.int .i32 fd, md]) (fnEntryState gzlibTU_fn_gzdopen m os [.int .i32 fd, md]) (annotateCStmt {} gzlibTU_fn_gzdopen.body)
    rw [h.prog_fnStatics_gzdopen, List.nil_append]; dsimp only [gzlibTU_fn_gzdopen, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
    simp only [List.zip, List.zipWith, List.take, List.length, List.reverse, List.reverseAux, List.map]
    have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
    have hmd_ne : md ≠ .undef := hmd.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, _, _, r, _⟩ => r ▸ Val.noConfusion)
    gz_only_decls
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_logOr_mk, vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, vcVarCont_some, isScalarPlaceTy_int, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_lt_zero (fun _ => vcBranch_int_ne_zero (by decide) ?_) (fun _ => ?_)
    · unfold vcStmtGen; unfold vcExprR; refine vcReturn_zero_ptr rfl ?_; dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨rfl, Or.inl ⟨rfl, OSLocalEffect.refl m os⟩⟩
    · rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_assign_var_mk]
      simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, vcAssignVarCont_some, vcExprR_cast_mk, vcExprR_call_mk, vcExprR_var_mk, RegEnv.lookup_nil]
      refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_malloc ?_; try dsimp only [CTy.unqual]; rw [hlu_libc "malloc" (by decide)]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; refine vcExprR_gzdopen_sz hsz_i32 ?_
      rw [vcCallArgs_nil_mk]; refine ⟨⟨BitVec.ofNat 64 19, by gz_ext_args2⟩, fun rv1 m1 os1 ⟨hos1, hle1, hres1⟩ => ?_⟩; subst os1
      simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, vcAssignStepCont_some, CTy.isConst, Sem.assignOpToBin?, List.not_mem_nil, not_false_eq_true, eq_self, true_and]
      rcases hres1 with ⟨rfl, hblks1⟩ | ⟨n1, tmpBid, tmpBlk0, hargs1, rfl, _, hge1, hlt1, htmp_none_m, htmp_m1, htmp_sz, _, htmp_p, htmp_k, _, hoth1⟩
      · apply vcCast_ptr_null; refine ⟨vst_null, ?_⟩; rw [vcBindVal_null, vcExprR_lit_mk]
        refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_))
        unfold vcStmtGen; unfold vcExprR; refine vcReturn_zero_ptr rfl ?_; dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨rfl, Or.inl ⟨rfl, OSLocalEffect.of_roExt (MemUnchanged.roExt ⟨hle1, hblks1⟩)⟩⟩
      · dsimp only at hle1 hge1 htmp_none_m hoth1
        have hn1 : n1 = BitVec.ofNat 64 19 := by
          dsimp only [Sem.ofIntCast, IntKind.bits, IntKind.signed] at hargs1
          exact (val_int_u64_inj (List.cons.inj hargs1).1).symm.trans (by decide)
        subst hn1
        have htmp_ne_err : tmpBid ≠ os.errnoBlk := fun heq => by subst heq; obtain ⟨_, heb, _⟩ := hlib.2.2.errnoValid; rw [htmp_none_m] at heb; cases heb
        have htmp_ne_str : os.strerrorBlk ≠ some tmpBid := fun hs => by have := hstr_some tmpBid hs; simp [htmp_none_m] at this
        have heff1 := OSLocalEffect.of_malloc_ok (os := os) hle1 hge1 hlt1 htmp_none_m htmp_m1 htmp_p htmp_k hoth1
        apply vcCast_ptr_ptr; refine ⟨vst_ptr _ _, fun toff htoff => ?_⟩; subst htoff; rw [vcExprR_lit_mk]
        refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_))
        dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
        -- `(void)snprintf(path, 19, "<fd:%d>", fd);`
        rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
        refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_snprintf ?_; try dsimp only [CTy.unqual]; rw [hlu_libc "snprintf" (by decide)]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
        unfold vcCallArgs; refine vcExprR_gzdopen_sz hsz_i32 ?_
        rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]; refine ⟨by decide, fun fmtBid hle_fmt baseFmt => ?_⟩
        dsimp only at hle_fmt
        let m2 := allocAt m1 fmtBid hle_fmt ("<fd:%d>".utf8ByteSize + 1) 1 .ro .global baseFmt (fun i => .byte (("<fd:%d>".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)
        have hro2 := allocAt_strLit_roExt hle_fmt baseFmt "<fd:%d>" (by decide); have heff2 := OSLocalEffect.step_roExt_same heff1 hro2
        have htmp_m2 : m2.blocks tmpBid = some tmpBlk0 := (hro2.2.1 tmpBid (lt_nextBlock_of_some htmp_m1)).trans htmp_m1
        have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := OSLocalEffect.to_libGlobalsOk hlib heff2 (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => rfl⟩) (fun _ => rfl)
        have hwr2 : Libc.validWritableRange m2 tmpBid 0 (BitVec.ofNat 64 19).toNat = true := validWritableRange_iff.mpr ⟨tmpBlk0, htmp_m2, htmp_p, inBounds_iff.mpr ⟨by decide, by rw [show (0 : Int64).toInt.toNat = 0 by decide, Nat.zero_add]; exact Nat.le_of_eq htmp_sz.symm⟩⟩
        (try dsimp only); rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
        refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; rw [vcCallArgs_nil_mk]
        refine ⟨⟨hlib2.validErrno, .ptr tmpBid 0, BitVec.ofNat 64 19, fmtBid, 0, [.int .i32 fd],
          by gz_ext_args2,
          (fun hc => Bool.noConfusion hc), gzdopen_strLit_fmt_ok hle_fmt baseFmt, Or.inr ⟨tmpBid, 0, rfl, hwr2⟩⟩, ?_⟩
        rintro _ m3 os3 ⟨hle3, hos3, buf_s, sz_s, fb_s, fo_s, va_s, _, hargs_s, rfl, hbody_s⟩
        subst os3
        have hargs_s' : [Val.ptr tmpBid 0, Val.int .u64 (BitVec.ofNat 64 19), Val.ptr fmtBid 0, Val.int .i32 fd] = buf_s :: Val.int .u64 sz_s :: Val.ptr fb_s fo_s :: va_s := by
          dsimp only [CallSpec.of_ext, List.length, List.drop, List.map, List.reverse, List.reverseAux, List.append, promoteVariadicArg_i32, Sem.ofIntCast, IntKind.bits, ite_signed_u64] at hargs_s
          repeat (first | rw [BitVec.ofInt_toInt] at hargs_s | rw [BitVec.ofInt_natCast] at hargs_s | rw [BitVec.ofNat_toNat] at hargs_s | rw [BitVec.setWidth_eq] at hargs_s)
          exact hargs_s
        have hbuf_s := (List.cons.inj hargs_s').1; have hsz_eq : sz_s = BitVec.ofNat 64 19 := (val_int_u64_inj (List.cons.inj (List.cons.inj hargs_s').2).1).symm; subst hsz_eq
        rcases hbody_s with ⟨hz, _⟩ | ⟨_, bb_s, ob_s, _, hbeq, _, _, hoth3, herr3, _, hbb3⟩
        · exact False.elim (by revert hz; decide)
        · have hbeq' := hbuf_s.trans hbeq; injection hbeq' with h1 h2; subst h1 h2
          have heff3 := OSLocalEffect.step_fresh_block_mut heff2 htmp_none_m (OSLocalEffect.of_snprintf_ok hlib2.validErrno (Option.isSome_iff_exists.mpr ⟨_, htmp_m2⟩) htmp_ne_err hle3 hoth3 herr3 hbb3)
          obtain ⟨tmpBlk3, htmp_m3, hwa3, hsl3⟩ := hbb3 htmp_ne_err tmpBlk0 htmp_m2
          obtain ⟨plen, _, hplen3⟩ := hsl3 (inBounds_iff.mpr ⟨by decide, by rw [show (0 : Int64).toInt.toNat = 0 by decide, Nat.zero_add]; exact Nat.le_of_eq htmp_sz.symm⟩)
          have htmp_k3 : tmpBlk3.kind = .heap := hwa3.metaEq.2.2.2.1.trans htmp_k
          have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := OSLocalEffect.to_libGlobalsOk hlib heff3 (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => rfl⟩) (fun _ => rfl)
          have hmd3 : OptCString m3 md := hmd.imp id fun ⟨mb, mo, ml, r, hsl⟩ => ⟨mb, mo, ml, r, by
            rw [strlenAt_of_blocks_eq (OSLocalEffect.blocks_eq_of_isSome heff3 (Option.isSome_iff_exists.mpr ⟨_, (strlenAt_spec hsl).choose_spec.1⟩) (fun ⟨_, hc, _⟩ => by cases hc) id id (fun heq => hmdd mb (r ▸ rfl) (Or.inl heq)) (fun _ => rfl))]; exact hsl⟩
          unfold vcCast; dsimp only [vcPureCast?, CTy.isVoid, CTy.unqual]
          -- `gz = gz_open(path, fd, mode);`
          rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
          refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_open ?_; try dsimp only [CTy.unqual]; rw [hlu_open]
          refine ⟨(gz_openSpec h userExt).sym_eq, (gz_openSpec h userExt).retTy_eq.symm, by rw [(gz_openSpec h userExt).paramTys_eq], (gz_openSpec h userExt).variadic_eq.symm, ?_⟩
          (try dsimp only); rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]; refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
          (try dsimp only); rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]; refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
          (try dsimp only); rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]; refine ⟨rfl, List.not_mem_nil, hmd_ne, ?_⟩
          rw [vcCallArgs_nil_mk]; dsimp only [HAppend.hAppend, Append.append, List.append, List.reverse, List.reverseAux, CTy.decay]
          have hco_op : Sem.coerceCallArgs m3 (gz_openSpec h userExt).spec.paramTys (gz_openSpec h userExt).spec.variadic [(.ptr tmpBid 0, .ptr (.int .i8)), (.int .i32 fd, .int .i32), (md, .ptr (.const_ (.int .i8)))] = some [.ptr tmpBid 0, .int .i32 fd, md] := by
            have hfd_cast : Sem.castVal m3 (.int .i32) (.int .i32 fd) = some (.int .i32 fd) := castVal_i32_eq m3 fd
            rw [(gz_openSpec h userExt).paramTys_eq, (gz_openSpec h userExt).variadic_eq]
            dsimp only [gzlibTU_fn_gz_open, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard, Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop, List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure]
            rw [hfd_cast]
            rcases hmd with rfl | ⟨_, _, _, rfl, _⟩ <;> rfl
          rw [hco_op, (gz_openSpec h userExt).pre_eq, (gz_openSpec h userExt).post_eq]
          refine ⟨⟨hlib3, .ptr tmpBid 0, fd, md, rfl, Or.inr ⟨tmpBid, 0, plen, rfl, hplen3⟩, hmd3, fun b hb hbad => by injection hb with h; subst h; exact hbad.elim htmp_ne_err htmp_ne_str, hmdd⟩, fun rv_op m4 os4 ⟨⟨_, herr4, hstr4, _, _, hdisj4⟩, alloc4, heff4, hna4, hpa4⟩ => ?_⟩
          have htmp_m4 : m4.blocks tmpBid = some tmpBlk3 := (OSLocalEffect.blocks_eq_of_isSome heff4 (Option.isSome_iff_exists.mpr ⟨_, htmp_m3⟩) (fun ⟨_, hc, _⟩ => by cases hc) id id htmp_ne_err (fun _ => hstr4)).trans htmp_m3
          have hfree_step : ∀ {post : ContPost} (gzV : Val),
              (∀ m5, m4.nextBlock ≤ m5.nextBlock → m5.blocks tmpBid = none → (∀ x, x ≠ tmpBid → m5.blocks x = m4.blocks x) →
                vcStmtListGen true prog zlibPointerConfig specs.toContracts prog.globalEnv (.typedef "gzFile" (.ptr (.structTy "gzFile_s")))
                  post
                  { regs := [("gz", gzV, .typedef "gzFile" (.ptr (.structTy "gzFile_s"))), ("path", .ptr tmpBid 0, .ptr (.int .i8)), ("mode", md, .ptr (.const_ (.int .i8))), ("fd", .int .i32 fd, .int .i32)], stack := [], mem := m5, os := os4 }
                  [.returnStmt (some (.var "gz"))]) →
              vcStmtListGen true prog zlibPointerConfig specs.toContracts prog.globalEnv (.typedef "gzFile" (.ptr (.structTy "gzFile_s")))
                post
                { regs := [("gz", gzV, .typedef "gzFile" (.ptr (.structTy "gzFile_s"))), ("path", .ptr tmpBid 0, .ptr (.int .i8)), ("mode", md, .ptr (.const_ (.int .i8))), ("fd", .int .i32 fd, .int .i32)], stack := [], mem := m4, os := os4 }
                [.expr (.call (.var "free") [.var "path"]), .returnStmt (some (.var "gz"))] := by
            intro post gzV hcont; rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
            refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_free ?_; try dsimp only [CTy.unqual]; rw [hlu_libc "free" (by decide)]
            refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            (try dsimp only); rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
            refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; rw [vcCallArgs_nil_mk]
            dsimp only [HAppend.hAppend, Append.append, List.append, List.reverse, List.reverseAux, CTy.decay, CallSpec.toCallContract, freeSpec, CallSpec.of_ext, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, List.length, List.drop, List.map, bind, Option.bind, pure, Pure.pure, ↓reduceIte]
            refine ⟨Or.inr ⟨tmpBid, rfl, tmpBlk3, htmp_m4, htmp_k3⟩, ?_⟩
            rintro _ m5 os5 ⟨_, hos5, hle5, _, hfr5⟩; subst hos5
            obtain ⟨hn5, ho5⟩ := hfr5 tmpBid rfl; exact hcont m5 hle5 hn5 ho5
          dsimp only [RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ↓reduceIte]; refine ⟨by decide, rfl, rfl, ?_⟩
          rcases hdisj4 with ⟨rfl, _, _⟩ | ⟨gw, rfl, hin4, _, _, hstrm4, hfm3, _, hgz4, _, _⟩
          · apply vcCast_ptr_null; refine ⟨vst_null, ?_⟩; dsimp only [vcBindVal, RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine hfree_step .null fun m5 hle5 hn5 ho5 => ?_
            rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
            refine ⟨rfl, by decide, Val.noConfusion, vcReturn_ptr_null ?_⟩; dsimp only [SymState.exitFn, List.map]; rw [hfs]
            have heff34 : OSLocalEffect m m4 os os4 [] (fun _ => False) (fun b => b = tmpBid) (fun _ => False) :=
              OSLocalEffect.trans_clean heff3 (heff4.mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => hc) (fun x hc => False.elim (hna4 rfl x hc))) (fun _ _ hc => hc) (fun _ hc => hc.elim id False.elim)
            have heff5 : OSLocalEffect m m5 os os4 [] (fun _ => False) (fun _ => False) (fun _ => False) :=
              OSLocalEffect.step_free_fresh heff34 htmp_none_m (OSLocalEffect.of_free_heap hle5 htmp_m4 htmp_k3 hn5 ho5) (fun _ ⟨h1, h2⟩ => h2 h1)
            exact ⟨hstr4, Or.inl ⟨rfl, heff5⟩⟩
          · apply vcCast_ptr_ptr; refine ⟨vst_ptr _ _, fun gzo hgzo => ?_⟩; subst hgzo; dsimp only [vcBindVal, RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine hfree_step (.ptr gw.gzBid 0) fun m5 hle5 hn5 ho5 => ?_
            rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
            refine ⟨rfl, by decide, Val.noConfusion, vcReturn_ptr_ptr ?_⟩; dsimp only [SymState.exitFn, List.map]; rw [hfs]
            have htmp_not_gw : tmpBid ∉ gw.ownedList := fun hm => by have := hfm3 tmpBid hm; simp [htmp_m3] at this
            have hgw_fm : ∀ b ∈ gw.ownedList, (m.blocks b).isNone = true := fun b hb => by
              cases hbm : m.blocks b with
              | none => rfl
              | some blk => exfalso; have hnb := hfm3 b hb; have hne : b ≠ os.errnoBlk := fun heq => by subst heq; obtain ⟨_, heb, _⟩ := hlib3.2.2.errnoValid; simp [heb] at hnb
                            have heq3 := OSLocalEffect.blocks_eq_of_isSome heff3 (Option.isSome_iff_exists.mpr ⟨_, hbm⟩) (fun ⟨_, hc, _⟩ => by cases hc) id id hne (fun _ => rfl); rw [heq3, hbm] at hnb; cases hnb
            have heff34 : OSLocalEffect m m4 os os4 [] (fun _ => False) (fun b => b = tmpBid ∨ alloc4 b) (fun _ => False) :=
              OSLocalEffect.trans_clean heff3 heff4 (fun _ _ hc => hc) (fun _ hc => hc)
            have heff5 : OSLocalEffect m m5 os os4 [] (fun _ => False) alloc4 (fun _ => False) :=
              OSLocalEffect.step_free_fresh heff34 htmp_none_m (OSLocalEffect.of_free_heap hle5 htmp_m4 htmp_k3 hn5 ho5) (fun _ ⟨h1, h2⟩ => h1.elim (fun he => False.elim (h2 he)) id)
            have hgz5 := GzStateInv.congr_blocks (fun b hb => ho5 b (fun heq => htmp_not_gw (heq ▸ hb))) (fun b _ hbm hbk _ => ho5 b (fun heq => by subst heq; rw [htmp_m4] at hbm; cases hbm; rw [htmp_k3] at hbk; cases hbk)) hgz4
            exact ⟨hstr4, Or.inr ⟨gw, alloc4, rfl, hgw_fm, hgz5, heff5, fun b ha => (hpa4 gw rfl hgz4 b ha).1, hstrm4, hin4⟩⟩
  let fspec := FrozenCallSpec.of_vcFn_osLocalEffect specs gzlibTU_fn_gzdopen (annotateCStmt {} gzlibTU_fn_gzdopen.body) Pre Post h.prog_fns_gzdopen (erase_annotateCStmt {} _)
    (fun q hq => by simp only [gzlibTU_fn_gzdopen, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl)
    (Or.inl rfl) (fun hp => hp.1)
    (fun _ _ ⟨hstr, hdisj⟩ => hdisj.elim (fun ⟨_, he⟩ => ⟨[], fun _ => False, fun _ => False, fun _ => False, he, hstr, fun _ _ => ⟨fun ht => False.elim (touchesBlock_nil _ ht), id⟩⟩)
      (fun ⟨_, alloced, _, _, _, he, _⟩ => ⟨[], fun _ => False, alloced, fun _ => False, he, hstr, fun _ _ => ⟨fun ht => False.elim (touchesBlock_nil _ ht), id⟩⟩))
    (fun hle hblks ⟨hstr, hdisj⟩ => ⟨hstr, hdisj.imp (fun ⟨hr, he⟩ => ⟨hr, he.post_ext hle hblks⟩) (fun ⟨gw, a, hr, hfm, hi, he, ha⟩ => ⟨gw, a, hr, hfm, GzStateInv.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hi, he.post_ext hle hblks, ha⟩)⟩)
    (fun hslot ⟨hlib, hss, fd, md, hargs, hmd, hmdd⟩ => ⟨hslot.libGlobalsOk hlib, fun sb hsb => by rw [hslot.agree sb (hslot.not_mem_of_some (Option.isSome_iff_exists.mp (hss sb hsb)).choose_spec)]; exact hss sb hsb,
      fd, md, hargs, hmd.imp id (fun ⟨b, o, l, r, hsl⟩ => ⟨b, o, l, r, by rwa [strlenAt_of_blocks_eq (hslot.agree b (hslot.not_mem_of_some (strlenAt_spec hsl).choose_spec.1))]⟩), hmdd⟩)
    (fun {m_clean m m_after os os' args rv bs} hslot hstk _ ⟨hstr, hdisj⟩ => ⟨hstr, hdisj.imp (fun ⟨hr, he⟩ => ⟨hr, he.post_drop hslot (fun _ _ h => h)⟩)
      fun ⟨gw, a, hr, hfm, hi, he, ha⟩ => ⟨gw, a, hr, fun b hb => by
        have hn := hfm b hb
        have hnb : b ∉ bs := fun hm => (by obtain ⟨_, hs, _⟩ := hslot.is_stack b hm; simp [hs] at hn)
        rw [← hslot.agree b hnb]; exact hn,
        GzStateInv.congr_blocks (fun b hb => dropBlks_blocks_not_mem _ _ (hslot.drop_blocks_eq_of_nonStack hstk (hi.owned_heap b hb).choose_spec.1 (by rw [(hi.owned_heap b hb).choose_spec.2.1]; decide)).1)
          (fun b _ hba hgk _ => dropBlks_blocks_not_mem _ _ (hslot.drop_blocks_eq_of_nonStack hstk hba (by rw [hgk]; decide)).1) hi, he.post_drop hslot (fun _ _ h => h), ha⟩⟩) hvc
  refine gz_to_contractSafe fspec rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzdopen rfl (fun q hq => by simp only [gzlibTU_fn_gzdopen, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> trivial)
    (fun v owned m os args hInv hcp _ hdisj_os => by
      dsimp only [gzdopen_contract] at hcp; split at hcp
      · rename_i fd md _
        exact ⟨hInv.toLibGlobalsOk, fun sb hsb => Option.isSome_iff_exists.mpr ⟨_, (hInv.strerrorValid hsb).2.2.2.choose_spec.1⟩, fd, md, rfl, hcp, hdisj_os md (by simp)⟩
      · exact False.elim hcp)
    (fun v owned m os args ret m' os' hInv hcp _ _ _ ⟨hstr, hdisj⟩ => by
      dsimp only [gzdopen_contract] at hcp; split at hcp
      · rcases hdisj with ⟨rfl, heff⟩ | ⟨gw, alloced, rfl, hfm, hgz_inv, heff, hasub, hstrm, hin⟩
        · exact ⟨.null, rfl, [], fun _ => False, fun _ => False, fun _ => False, owned, v, heff, fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim),
            fun _ hf => False.elim hf, fun _ h => Or.inl h, by simp [gzdopen_contract], hInv.os_ro heff hstr⟩
        · obtain ⟨ha_own, hownf, hInv'⟩ := hInv.add_gz gw hfm hgz_inv heff hasub hstr (GzStrmMsgSafe.of_stream_none hgz_inv hstrm)
            (GzRest.of_in_none hgz_inv hin)
          exact ⟨.ptr gw.gzBid 0, rfl, [], fun _ => False, alloced, fun _ => False, (fun b => owned b ∨ b ∈ gw.ownedList), v.addGz (.ptr gw.gzBid 0), heff,
            fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim), ha_own, hownf, by simp [gzdopen_contract], hInv'⟩
      · exact False.elim hcp)

theorem gzbuffer_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzbuffer_contract := by
  let extra : List Val → Prop := fun rest => ∃ sz : BitVec 32, rest = [.int .u32 sz]
  let retOk : Val → Prop := fun v => ∃ r : BitVec 32, v = .int .i32 r
  have hvc : vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzlibTU_fn_gzbuffer (annotateCStmt {} gzlibTU_fn_gzbuffer.body)
      (GzFilePre prog gEnv m0 os0 extra) (GzFileMutPost prog gEnv retOk) := by
    rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
    rintro m os _ _ _ ⟨hlib, file, _, rfl, ⟨sz, rfl⟩, hfile⟩
    change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzbuffer" ++ prog.globalEnv) _ _ _ _
    rw [h.prog_fnStatics_gzbuffer, List.nil_append]; dsimp only [gzlibTU_fn_gzbuffer, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
    simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
    have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
    gz_file_entry hfn_ne
    rcases hfile with rfl | ⟨gw, rfl, hgz_inv, hfresh⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_); gz_steps h
      exact ⟨⟨_, rfl⟩, rfl, Or.inl (OSLocalEffect.refl m os)⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
      gz_assign_state
      have hinv0 := hgz_inv; rcases hgz_inv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, size, _, _, _, past, _, _, skip, err, xHave, xPos, f1, _, f3, _, _, _, f7, _, _, f10, f11, f12, f13, b1, b2, _, _, _, b6, b7, b8, b9, b10, hmr, _, hsz0, _, _⟩
      have hok_g := gzStateLayoutOK_of_init h
      have hmode_rv := (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2
      have hsz_rv := (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).2
      have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true ((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "size" (.int .u32 (BitVec.ofNat 32 size))) :=
        ((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) hmode_rv).withField (by gz_schema_field_tac) hsz_rv
      -- `if (state->mode != GZ_READ && state->mode != GZ_WRITE) return -1;`
      rw [vcStmtListGen_cons_mk]
      refine vcStmt_if_bad_mode h rfl hsat (by vc_field_vals_tac) b1 ?_
      -- `if (state->size != 0) return -1;`
      have hua_ui : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
      have hua_uu : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
      have hpr_u : IntKind.u32.promote = .u32 := rfl
      have hsz_nat : (BitVec.ofNat 32 size).toNat = size := by have := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl f3; exact Nat.mod_eq_of_lt this
      rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprR; gz_read h, hsat, "size"; rw [vcExprR_lit_mk]
      refine vcBinary_u32_lit0_ne hsz_nat rfl (fun _ => ?_) (fun hsz0_c => ?_)
      · unfold vcStmtGen; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_); dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨⟨_, rfl⟩, rfl, Or.inl (OSLocalEffect.refl m os)⟩
      · subst hsz0_c
        -- `if ((size << 1) < size) return -1;`
        dsimp only; rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; unfold vcExprR
        rw [vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR
        unfold vcBinary; dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hpr_u]
        simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        refine ⟨by decide, ?_⟩
        rw [vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
        dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua_uu]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        refine ⟨trivial, ?_⟩; rw [show (BitVec.ofInt 32 1).toInt.toNat = 1 by decide]
        refine vcBranch_cmpOrd_u32_lt (fun _ => ?_) (fun hlt_sh => ?_)
        · unfold vcStmtGen; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_); dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨⟨_, rfl⟩, rfl, Or.inl (OSLocalEffect.refl m os)⟩
        · have hsz_lt31 : sz.toNat < 2 ^ 31 := (Math.gzbuffer_shift_guard (UInt32.ofBitVec sz) (fun hc => hlt_sh (UInt32.lt_iff_toNat_lt.mp hc))).1
          -- `if (size < 8) size = 8; state->want = size; return 0;`
          let J_sz : SymState → Prop := fun s1 => ∃ sz' : BitVec 32, 8 ≤ sz'.toNat ∧ sz'.toNat < 2 ^ 31 ∧
            s1 = { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("size", .int .u32 sz', .int .u32), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := m, os := os }
          refine vcStmtListGen_split1 J_sz (by intro _; rfl) (by intro _; rfl) ?_ ?_
          · unfold vcStmtGen; unfold vcExprR; rw [vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR
            unfold vcBinary; dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua_ui]
            simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            refine ⟨trivial, ?_⟩; rw [show (BitVec.ofInt 32 8).toNat = 8 by decide]
            refine vcBranch_cmpOrd_u32_lt (fun _ => ?_) (fun hlt8 => ⟨sz, by omega, hsz_lt31, rfl⟩)
            unfold vcStmtGen; unfold vcExprDiscard; dsimp only [RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
            unfold vcExprR; refine ⟨by decide, rfl, rfl, vcCast_i32_to_u32 ⟨vst_int _, vcBindVal_u32 fun v hv => by
              dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨v, ?_, ?_, rfl⟩ <;> (rw [hv]; decide)⟩⟩
          · rintro _ ⟨sz', hlo', hhi', rfl⟩
            rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; gz_write_discard h, hsat, "want"; apply vcCast_u32; refine ⟨vst_int _, fun m1 _ hsat1 hmut1 => ?_⟩
            rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; apply vcReturn_i32; dsimp only [SymState.exitFn, List.map]; rw [hfs]
            have heff1 : OSLocalEffect m m1 os os [(gw.gzBid, 44, 48)] (fun _ => False) (fun _ => False) (fun _ => False) :=
              OSLocalEffect.step_range_in (OSLocalEffect.refl_mr m os _) hmut1 (Option.isSome_iff_exists.mpr ⟨_, hgz_blk.choose_spec.1⟩) (by change 44 ≤ 0 + 44; omega) (by change 0 + 44 + 4 ≤ 48; omega)
            have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
            have hgz_inv1 : GzStateInv prog.tags gEnv m1 gw := by
              have hdisj : ∀ r ∈ [(gw.gzBid, 44, 48)], (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧ (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by intro r hr; simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide
              have hpr := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd) (hd : 48 ≤ fd.off ∨ fd.off + fd.sz ≤ 44) => readField?_gz_of_osLocalEffect h heff1 hgz_blk.choose_spec.1 hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
              refine gzStateInv_of_gz_mut (herr_rng' := b2.2) (clearMsg := false) (wantN := sz'.toNat) (past' := past) (skip' := skip) (err' := err) (xHaveN := xHave) (xPos' := xPos)
                h hlib hinv0 hfresh (heff1.congr_freed fun _ => by simp) rfl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl) hdisj
                (hsat1.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl)
                (by unfold readIntField?; rw [hpr "past" _ (by gz_schema_field_tac) (by decide)]; exact f7)
                (by unfold readIntField?; rw [hpr "skip" _ (by gz_schema_field_tac) (by decide)]; exact f10)
                (by unfold readIntField?; rw [hpr "err" _ (by gz_schema_field_tac) (by decide)]; exact f11)
                (by unfold readNatField?; rw [readField?_eq_of_osLocalEffect_ranges heff1 hgz_blk.choose_spec.1 hgz_ne_err id (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_int]; dsimp only; decide)]; exact f12)
                (by unfold readIntField?; rw [readField?_eq_of_osLocalEffect_ranges heff1 hgz_blk.choose_spec.1 hgz_ne_err id (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_typedef, sizeofTy_int]; dsimp only; decide)]; exact f13)
                (fun hm => by rw [hm] at f1; cases f1; obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl; exact ⟨eof, by unfold readIntField?; rw [hpr "eof" _ (by gz_schema_field_tac) (by decide)]; exact he, Or.inr he⟩)
                ⟨fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide, b2.1⟩ hlo' hhi' (fun sz0 hs0 => by rw [f3] at hs0; cases hs0; exact Or.inl rfl)
                ⟨b6, b7, b8, b9, fun hm => by rw [hm] at f1; cases f1; exact b10 rfl⟩
                (fun _ => ⟨(hsz0 rfl).2.2.2.1, by unfold readNatField?; rw [readField?_strm_of_osLocalEffect h heff1 hgz_blk.choose_spec.1 hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)]; exact (hsz0 rfl).2.2.2.2.2.1⟩)
                (fun sz0 hs0 hpos => by rw [f3] at hs0; cases hs0; omega) (fun sz0 hs0 hpos => by rw [f3] at hs0; cases hs0; omega)
            refine ⟨⟨_, rfl⟩, rfl, Or.inr ⟨gw.gzBid, false, fun _ => False, rfl, OSLocalEffect.ranges_to_block1 (fun r hr => by simp at hr; subst hr; rfl) heff1, fun gw2 hbid2 hinv2 => ?_⟩⟩
            cases gzWitness_eq_of_inv hbid2.symm hinv0 hinv2
            exact ⟨hgz_inv1, fun _ hf => False.elim hf, gzStrmMsgSafe_of_osLocalEffect h heff1 hgz_blk.choose_spec.1 hgz_ne_err id rfl
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega),
              gzRest_of_osLocalEffect h heff1 hgz_blk.choose_spec.1 hgz_ne_err id rfl
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)⟩
  refine gzFileMut_to_contractSafe (gzFileMutSpec _ gzlibTU_fn_gzbuffer h.prog_fns_gzbuffer (fun q hq => by simp only [gzlibTU_fn_gzbuffer, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl) (Or.inl rfl) hvc)
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzbuffer rfl (fun q hq => by simp only [gzlibTU_fn_gzbuffer, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> trivial)
    (fun v _ _ args hcp _ => by
      dsimp only [gzbuffer_contract] at hcp; split at hcp
      · rename_i f sz _; exact ⟨f, [.int .u32 sz], rfl, hcp, ⟨sz, rfl⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzbuffer_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, castVal_i32_eq _ r, by simp [gzbuffer_contract]⟩
      · exact False.elim hcp)

private theorem gztell64_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzlibTU_fn_gztell64 (annotateCStmt {} gzlibTU_fn_gztell64.body)
      (GzFilePre prog gEnv m0 os0 (· = [])) (GzFileRoPost (fun v => ∃ r : BitVec 64, v = .int .i64 r)) := by
  rw [vcFn_nonVoid (ty := .typedef "z_off64_t" (.int .i64)) rfl rfl rfl]
  rintro m os _ _ _ ⟨_, file, _, rfl, rfl, hfile⟩
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gztell64" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gztell64, List.nil_append]; dsimp only [gzlibTU_fn_gztell64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : m.freeStack [] = m := by cases m; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
  gz_file_entry hfn_ne
  rcases hfile with rfl | ⟨gw, rfl, hgz_inv, _⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_); gz_steps h
    exact ⟨⟨_, rfl⟩, OSLocalEffect.refl m os, rfl⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    rcases hgz_inv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, past, _, _, skip, _, _, xPos, f1, _, _, _, _, _, f7, _, _, f10, _, _, f13, b1, _, _, _, _, b6, b7, _⟩
    have hok_g := gzStateLayoutOK_of_init h; have hok_x := gzFileLayoutOK_of_init h
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true (((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "past" (.int .i32 (BitVec.ofInt 32 past))).set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
      (((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
        (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f7).2.2).withField (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10).2.2
    have hsx : StructAt prog.tags m gw.gzBid 0 gzFileSchema true (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
      (by simpa using gzState_x_member hsat hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
    have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by obtain ⟨h1, h2, _⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have hski : (BitVec.ofInt 64 skip).toInt = skip := by obtain ⟨h1, h2, _⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [vcStmtListGen_cons_mk]
    refine vcStmt_if_bad_mode h rfl hsat (by vc_field_vals_tac) b1 ?_
    rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    unfold vcExprR; unfold vcExprR; gz_read h, hsat, "past"; unfold vcBranch; dsimp only [vcTruthy]
    have hxp_lo := (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).1
    have hxp_hi := (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.1
    refine ⟨fun _ => by
        unfold vcExprR
        refine vcBinary_i64_i32_addsub (Or.inl rfl) rfl rfl (by dsimp only [IntKind.bits]; rw [hpi, show (BitVec.ofInt 32 0).toInt = 0 by decide]; unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
        simp only [↓reduceIte]; apply vcReturn_i64 rfl
        dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨⟨_, rfl⟩, OSLocalEffect.refl m os, rfl⟩,
      fun _ => by
        gz_read h, hsat, "skip"
        refine vcBinary_i64_addsub (Or.inl rfl) rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hpi, hski]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega) (vcReturn_i64 rfl ?_)
        dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨⟨_, rfl⟩, OSLocalEffect.refl m os, rfl⟩⟩

private theorem gztell64_params_scalar : ∀ q ∈ gzlibTU_fn_gztell64.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzlibTU_fn_gztell64, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl

private noncomputable def gztell64Spec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gztell64 (GzFilePre prog gEnv m0 os0 (· = [])) (GzFileRoPost (fun v => ∃ r : BitVec 64, v = .int .i64 r)) :=
  gzFileRoSpec (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzlibTU_fn_gztell64 h.prog_fns_gztell64 gztell64_params_scalar rfl (gztell64_vcFn h userExt)

theorem gztell64_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gztell64_contract :=
  gzFileRo_to_contractSafe (gztell64Spec h userExt) rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gztell64 rfl (fun q hq => by simp only [gzlibTU_fn_gztell64, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (fun v _ _ args hcp _ => by cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨f, [], rfl, hcp, rfl⟩)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by subst hr; cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨.int .i64 r, castVal_typedef_i64_eq _ _ r, by simp [gztell64_contract]⟩)

theorem gztell_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gztell_contract := by
  let specs : SpecEnv prog zlibPointerConfig (zlibExt userExt) := SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) (gztell64Spec h userExt).spec
  have hvc : vcFn prog zlibPointerConfig specs gzlibTU_fn_gztell (annotateCStmt {} gzlibTU_fn_gztell.body) (GzFilePre prog gEnv m0 os0 (· = [])) (GzFileRoPost (fun v => ∃ r : BitVec 64, v = .int .i64 r)) := by
    rw [vcFn_nonVoid (ty := .typedef "z_off_t" (.int .i64)) rfl rfl rfl]; rintro m os _ _ _ hp
    rcases hp with ⟨hlib, file, _, rfl, rfl, hfile⟩; have hp' : GzFilePre prog gEnv m0 os0 (· = []) m os [file] := ⟨hlib, file, [], rfl, rfl, hfile⟩
    change vcStmt prog zlibPointerConfig specs (prog.fnStatics "gztell" ++ prog.globalEnv) _ _ _ _
    rw [h.prog_fnStatics_gztell, List.nil_append]; dsimp only [gzlibTU_fn_gztell, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
    simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    gz_step_ret_call; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gztell64 ?_
    have hlu : specs "gztell64" = some (gztell64Spec h userExt).spec := (gztell64Spec h userExt).insert_lookup _
    try dsimp only [CTy.unqual, SpecEnv.toContracts]; rw [hlu]; dsimp only [Option.map_some, CallSpec.toCallContract]
    refine ⟨(gztell64Spec h userExt).sym_eq, (gztell64Spec h userExt).retTy_eq.symm, by rw [(gztell64Spec h userExt).paramTys_eq], (gztell64Spec h userExt).variadic_eq.symm, ?_⟩
    unfold vcCallArgs; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
    refine ⟨rfl, by decide, hfn_ne, ?_⟩; unfold vcCallArgs
    have hco : Sem.coerceCallArgs m (gztell64Spec h userExt).spec.paramTys (gztell64Spec h userExt).spec.variadic [(file, .ptr (.structTy "gzFile_s"))] = some [file] := by
      rw [(gztell64Spec h userExt).paramTys_eq, (gztell64Spec h userExt).variadic_eq]; rcases hfile with rfl | ⟨_, rfl, _⟩ <;> rfl
    change match Sem.coerceCallArgs m (gztell64Spec h userExt).spec.paramTys (gztell64Spec h userExt).spec.variadic [(file, .ptr (.structTy "gzFile_s"))] with
      | some coerced => _ | none => False
    rw [hco, (gztell64Spec h userExt).pre_eq, (gztell64Spec h userExt).post_eq]
    refine ⟨hp', fun rv m1 os1 ⟨⟨r, hr⟩, heff, hstr⟩ => ?_⟩; subst hr
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, decide_true, ↓reduceIte, vcDiscardAssignStepCont_some, Sem.assignOpToBin?, List.not_mem_nil, not_false_eq_true, eq_self, true_and]
    apply vcCast_i64 rfl; refine ⟨vst_int _, vcBindVal_i64 fun v _ => ?_⟩
    dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    exact gzOff64Wrap_ret_vc rfl ⟨⟨v, rfl⟩, heff, hstr⟩
  exact gzFileRo_to_contractSafe (gzFileRoSpec specs gzlibTU_fn_gztell h.prog_fns_gztell (fun q hq => by simp only [gzlibTU_fn_gztell, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl) rfl hvc)
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gztell rfl (fun q hq => by simp only [gzlibTU_fn_gztell, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (fun v _ _ args hcp _ => by cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨f, [], rfl, hcp, rfl⟩)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by subst hr; cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨.int .i64 r, castVal_typedef_i64_eq _ _ r, by simp [gztell_contract]⟩)

private theorem gzoffset64_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (gzlibLibcSpecEnv h userExt) gzlibTU_fn_gzoffset64 (annotateCStmt {} gzlibTU_fn_gzoffset64.body)
      (GzFilePre prog gEnv m0 os0 (· = [])) (GzFileRoPost (fun v => ∃ r : BitVec 64, v = .int .i64 r)) := by
  let specs := gzlibLibcSpecEnv h userExt
  rw [vcFn_nonVoid (ty := .typedef "z_off64_t" (.int .i64)) rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, file, _, rfl, rfl, hfile⟩
  change vcStmt prog zlibPointerConfig specs (prog.fnStatics "gzoffset64" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzoffset64, List.nil_append]; dsimp only [gzlibTU_fn_gzoffset64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
  gz_file_entry hfn_ne
  rcases hfile with rfl | ⟨gw, rfl, hgz_inv, hfresh⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_); gz_steps h
    exact ⟨⟨_, rfl⟩, OSLocalEffect.refl m os, rfl⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    rcases hgz_inv with ⟨-, hgz_blk, ⟨_, -, -, hpath_f⟩, -, mode, fd, size, _, _, _, _, _, _, _, _, _, _, f1, f2, f3, -, -, -, -, -, -, -, -, -, -, b1, -, -, -, -, -, -, -, -, -, -, -, hsz0, hread, -⟩
    have hok_g := gzStateLayoutOK_of_init h; have hok_z := zStreamLayoutOK_of_init h
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true ((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "fd" (.int .i32 (BitVec.ofInt 32 fd))) :=
      ((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
        (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f2).2.2
    rw [vcStmtListGen_cons_mk]
    refine vcStmt_if_bad_mode h rfl hsat (by vc_field_vals_tac) b1 ?_
    -- `offset = LSEEK(state->fd, 0, SEEK_CUR);`
    rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_LSEEK ?_; dsimp only [CTy.unqual, specs, gzlibLibcSpecEnv, SpecEnv.toContracts, Option.map_some]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; gz_read h, hsat, "fd"
    rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
    refine ⟨⟨hlib.validErrno, BitVec.ofInt 32 fd, 0, BitVec.ofInt 32 1, by gz_ext_args2⟩, ?_⟩
    rintro _ m1 os1 ⟨heo1, lret, _, rfl⟩
    have hos1 := heo1.1; subst os1; have heff1 := OSLocalEffect.of_errnoOnly_valid hlib.validErrno heo1
    have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
    have hsat1 := hsat.of_blocks_eq (heo1.2.2.1 gw.gzBid hgz_ne_err)
    dsimp only [RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨by decide, rfl, rfl, ?_⟩
    apply vcCast_i64 rfl; refine ⟨vst_int _, vcBindVal_i64 fun ov hov => ?_⟩
    -- `if (offset < 0) return -1;`
    dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; rw [vcExprR_lit_mk]
    refine vcBinary_i64_i32_cmp (Or.inr (Or.inr (Or.inl rfl))) rfl rfl ?_
    have hlr : ov.toInt = lret.toInt := by rw [hov]; change (BitVec.ofInt 64 lret.toBitVec.toInt).toInt = lret.toBitVec.toInt; simp
    refine vcBranch_cmpOrd_i64_lt_zero hlr (fun _ => by gz_steps h; exact ⟨⟨_, rfl⟩, heff1, rfl⟩) (fun hneg => ?_)
    -- `if (state->mode == GZ_READ) offset -= state->strm.avail_in; return offset;`
    let J_off : SymState → Prop := fun s1 => ∃ off' : BitVec 64, s1 = { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("offset", .int .i64 off', .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := m1, os := os }
    refine vcStmtListGen_split1 J_off (by intro _; rfl) (by intro _; rfl) ?_ ?_
    · unfold vcStmtGen; unfold vcExprR; gz_read h, hsat1, "mode"; unfold vcExprR; refine vcBinary_i32_eq ?_
      rcases b1 with rfl | rfl
      · refine vcBranch_int_ne_zero (by decide) ?_
        have hav : ∃ availIn, readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn := by
          rcases Nat.eq_zero_or_pos size with rfl | hpos
          · exact ⟨0, by rw [readNatField?_congr_block prog.tags (heo1.2.2.1 gw.gzBid hgz_ne_err)]; exact (hsz0 rfl).2.2.2.2.2.1⟩
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, av, _, hav, _⟩, _⟩ := hread ⟨hpos, rfl⟩
            exact ⟨av, by rw [readNatField?_congr_block prog.tags (heo1.2.2.1 gw.gzBid hgz_ne_err)]; exact hav⟩
        obtain ⟨availIn, hav_f⟩ := hav
        have hav_lt := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl hav_f
        have hsz1 : StructAt prog.tags m1 gw.gzBid 136 zStreamSchema true (FieldVals.empty.set "avail_in" (.int .u32 (BitVec.ofNat 32 availIn))) :=
          (by simpa using gzState_strm_member hsat1 hok_z : StructAt prog.tags m1 gw.gzBid 136 zStreamSchema true FieldVals.empty).withField (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hav_f).2
        unfold vcStmtGen; unfold vcExprDiscard; refine vcExprR_member_arrow_strm_avail_in h rfl (by decide) hsz1 (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨by decide, rfl, rfl, Val.noConfusion, ?_⟩
        have hlr_lt : lret.toInt < 2 ^ 63 := @BitVec.toInt_lt 64 lret.toBitVec
        refine vcBinary_i64_u32_sub rfl rfl (by rw [hlr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav_lt]; unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
        exact vcCast_i64 rfl ⟨vst_int _, vcBindVal_i64 fun nv _ => ⟨nv, rfl⟩⟩
      · exact vcBranch_int_eq_zero (by decide) ⟨_, rfl⟩
    · rintro _ ⟨off', rfl⟩; rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
      refine ⟨rfl, by decide, Val.noConfusion, vcReturn_i64 rfl ?_⟩; dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨⟨off', rfl⟩, heff1, rfl⟩

private theorem gzoffset64_params_scalar : ∀ q ∈ gzlibTU_fn_gzoffset64.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzlibTU_fn_gzoffset64, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl

private noncomputable def gzoffset64Spec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gzoffset64 (GzFilePre prog gEnv m0 os0 (· = [])) (GzFileRoPost (fun v => ∃ r : BitVec 64, v = .int .i64 r)) :=
  gzFileRoSpec (gzlibLibcSpecEnv h userExt) gzlibTU_fn_gzoffset64 h.prog_fns_gzoffset64 gzoffset64_params_scalar rfl (gzoffset64_vcFn h userExt)

theorem gzoffset64_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzoffset64_contract :=
  gzFileRo_to_contractSafe (gzoffset64Spec h userExt) rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzoffset64 rfl (fun q hq => by simp only [gzlibTU_fn_gzoffset64, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (fun v _ _ args hcp _ => by cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨f, [], rfl, hcp, rfl⟩)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by subst hr; cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨.int .i64 r, castVal_typedef_i64_eq _ _ r, by simp [gzoffset64_contract]⟩)

theorem gzoffset_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzoffset_contract := by
  let specs : SpecEnv prog zlibPointerConfig (zlibExt userExt) := SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) (gzoffset64Spec h userExt).spec
  have hvc : vcFn prog zlibPointerConfig specs gzlibTU_fn_gzoffset (annotateCStmt {} gzlibTU_fn_gzoffset.body) (GzFilePre prog gEnv m0 os0 (· = [])) (GzFileRoPost (fun v => ∃ r : BitVec 64, v = .int .i64 r)) := by
    rw [vcFn_nonVoid (ty := .typedef "z_off_t" (.int .i64)) rfl rfl rfl]; rintro m os _ _ _ hp
    rcases hp with ⟨hlib, file, _, rfl, rfl, hfile⟩; have hp' : GzFilePre prog gEnv m0 os0 (· = []) m os [file] := ⟨hlib, file, [], rfl, rfl, hfile⟩
    change vcStmt prog zlibPointerConfig specs (prog.fnStatics "gzoffset" ++ prog.globalEnv) _ _ _ _
    rw [h.prog_fnStatics_gzoffset, List.nil_append]; dsimp only [gzlibTU_fn_gzoffset, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
    simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    gz_step_ret_call; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gzoffset64 ?_
    have hlu : specs "gzoffset64" = some (gzoffset64Spec h userExt).spec := (gzoffset64Spec h userExt).insert_lookup _
    try dsimp only [CTy.unqual, SpecEnv.toContracts]; rw [hlu]; dsimp only [Option.map_some, CallSpec.toCallContract]
    refine ⟨(gzoffset64Spec h userExt).sym_eq, (gzoffset64Spec h userExt).retTy_eq.symm, by rw [(gzoffset64Spec h userExt).paramTys_eq], (gzoffset64Spec h userExt).variadic_eq.symm, ?_⟩
    unfold vcCallArgs; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
    refine ⟨rfl, by decide, hfn_ne, ?_⟩; unfold vcCallArgs
    have hco : Sem.coerceCallArgs m (gzoffset64Spec h userExt).spec.paramTys (gzoffset64Spec h userExt).spec.variadic [(file, .ptr (.structTy "gzFile_s"))] = some [file] := by
      rw [(gzoffset64Spec h userExt).paramTys_eq, (gzoffset64Spec h userExt).variadic_eq]; rcases hfile with rfl | ⟨_, rfl, _⟩ <;> rfl
    change match Sem.coerceCallArgs m (gzoffset64Spec h userExt).spec.paramTys (gzoffset64Spec h userExt).spec.variadic [(file, .ptr (.structTy "gzFile_s"))] with
      | some coerced => _ | none => False
    rw [hco, (gzoffset64Spec h userExt).pre_eq, (gzoffset64Spec h userExt).post_eq]
    refine ⟨hp', fun rv m1 os1 ⟨⟨r, hr⟩, heff, hstr⟩ => ?_⟩; subst hr
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, decide_true, ↓reduceIte, vcDiscardAssignStepCont_some, Sem.assignOpToBin?, List.not_mem_nil, not_false_eq_true, eq_self, true_and]
    apply vcCast_i64 rfl; refine ⟨vst_int _, vcBindVal_i64 fun v _ => ?_⟩
    dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    exact gzOff64Wrap_ret_vc rfl ⟨⟨v, rfl⟩, heff, hstr⟩
  exact gzFileRo_to_contractSafe (gzFileRoSpec specs gzlibTU_fn_gzoffset h.prog_fns_gzoffset (fun q hq => by simp only [gzlibTU_fn_gzoffset, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl) rfl hvc)
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzoffset rfl (fun q hq => by simp only [gzlibTU_fn_gzoffset, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (fun v _ _ args hcp _ => by cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨f, [], rfl, hcp, rfl⟩)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by subst hr; cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨.int .i64 r, castVal_typedef_i64_eq _ _ r, by simp [gzoffset_contract]⟩)

theorem gzeof_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzeof_contract := by
  have hvc : vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzlibTU_fn_gzeof (annotateCStmt {} gzlibTU_fn_gzeof.body)
      (GzFilePre prog gEnv m0 os0 (· = [])) (GzFileRoPost (fun v => ∃ r : BitVec 32, v = .int .i32 r)) := by
    rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]; rintro m os _ _ _ ⟨_, file, _, rfl, rfl, hfile⟩
    change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzeof" ++ prog.globalEnv) _ _ _ _
    rw [h.prog_fnStatics_gzeof, List.nil_append]; dsimp only [gzlibTU_fn_gzeof, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
    simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    have hfs : m.freeStack [] = m := by cases m; simp [Mem.freeStack]
    have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
    gz_file_entry hfn_ne
    rcases hfile with rfl | ⟨gw, rfl, hgz_inv, _⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_); gz_steps h; exact ⟨⟨_, rfl⟩, OSLocalEffect.refl m os, rfl⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
      gz_assign_state
      rcases hgz_inv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, past, _, _, _, _, _, _, f1, _, _, _, _, _, f7, _, _, _, _, _, _, b1, _⟩
      have hok_g := gzStateLayoutOK_of_init h
      have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true ((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "past" (.int .i32 (BitVec.ofInt 32 past))) :=
        ((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
          (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f7).2.2
      have hmi : (BitVec.ofInt 32 mode).toInt = mode := by rcases b1 with rfl | rfl <;> decide
      rw [vcStmtListGen_cons_mk]
      refine vcStmt_if_bad_mode h rfl hsat (by vc_field_vals_tac) b1 ?_
      rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; gz_read h, hsat, "mode"; unfold vcExprR; refine vcBinary_i32_eq ?_; rw [hmi, show (BitVec.ofInt 32 7247).toInt = 7247 by decide]
      rcases b1 with rfl | rfl
      · simp only [decide_true, ↓reduceIte]; apply vcBranch_int_ne_zero (by decide); gz_read h, hsat, "past"; apply vcReturn_i32; dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨⟨_, rfl⟩, OSLocalEffect.refl m os, rfl⟩
      · simp only [show ¬ ((31153 : Int) = 7247) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl; unfold vcExprR; apply vcReturn_i32; dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨⟨_, rfl⟩, OSLocalEffect.refl m os, rfl⟩
  exact gzFileRo_to_contractSafe (gzFileRoSpec _ gzlibTU_fn_gzeof h.prog_fns_gzeof (fun q hq => by simp only [gzlibTU_fn_gzeof, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl) rfl hvc)
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzeof rfl (fun q hq => by simp only [gzlibTU_fn_gzeof, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (fun v _ _ args hcp _ => by cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨f, [], rfl, hcp, rfl⟩)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by subst hr; cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨.int .i32 r, castVal_i32_eq _ r, by simp [gzeof_contract]⟩)

theorem gzclearerr_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzclearerr_contract := by
  let specs : SpecEnv prog zlibPointerConfig (zlibExt userExt) := SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) (gz_errorCoreSpec h userExt).spec
  have hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract := by
    have h1 : specs "gz_error" = some (gz_errorCoreSpec h userExt).spec := (gz_errorCoreSpec h userExt).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hvc : vcFn prog zlibPointerConfig specs gzlibTU_fn_gzclearerr (annotateCStmt {} gzlibTU_fn_gzclearerr.body)
      (GzFilePre prog gEnv m0 os0 (· = [])) (GzFileMutPost prog gEnv (· = .void)) := by
    rw [vcFn_void rfl rfl]; rintro m os _ _ _ ⟨hlib, file, _, rfl, rfl, hfile⟩
    change vcStmt prog zlibPointerConfig specs (prog.fnStatics "gzclearerr" ++ prog.globalEnv) _ _ _ _
    rw [h.prog_fnStatics_gzclearerr, List.nil_append]; dsimp only [gzlibTU_fn_gzclearerr, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
    simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
    have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
    gz_file_entry hfn_ne
    rcases hfile with rfl | ⟨gw, rfl, hgz_inv, hfresh⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_); unfold vcStmtGen; refine ⟨rfl, ?_⟩; dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨rfl, rfl, Or.inl (OSLocalEffect.refl m os)⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
      gz_assign_state
      have hinv0 := hgz_inv
      rcases hgz_inv with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, _, _⟩, hplen_m, hpath_f⟩, hmsg_m,
        mode, _, size, want, _, _, past, _, _, skip, err, xHave, xPos, f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13,
        b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, _, hsz0, hread0, hwrite0⟩
      have hok_g := gzStateLayoutOK_of_init h
      have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))) :=
        (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2
      have hmi : (BitVec.ofInt 32 mode).toInt = mode := by rcases b1 with rfl | rfl <;> decide
      have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
      have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
      have hmb_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmb => by
        dsimp only [GzWitness.ownedList] at hnd; rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
        have ⟨h1, h2⟩ := List.nodup_cons.mp hnd; have ⟨h3, _⟩ := List.nodup_cons.mp h2; exact ⟨fun he => h1 (by simp [he]), fun he => h3 (by simp [he])⟩
      rw [vcStmtListGen_cons_mk]
      refine vcStmt_if_bad_mode h rfl hsat (by vc_field_vals_tac) b1 ?_
      -- `if (state->mode == GZ_READ) { state->eof = 0; state->past = 0; } gz_error(state, Z_OK, NULL);`
      let J_cl : SymState → Prop := fun s1 => ∃ (past1 : Int), s1.stack = [] ∧ s1.os = os ∧
        s1.regs = [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] ∧
        OSLocalEffect m s1.mem os os [(gw.gzBid, 88, 96)] (fun _ => False) (fun _ => False) (fun _ => False) ∧
        readIntField? prog.tags s1.mem (.ptr gw.gzBid 0) "gz_state" "past" = some past1 ∧
        (mode = 7247 → readIntField? prog.tags s1.mem (.ptr gw.gzBid 0) "gz_state" "eof" = some 0)
      refine vcStmtListGen_split1 J_cl (by intro _; rfl) (by intro _; rfl) ?_ ?_
      · unfold vcStmtGen; unfold vcExprR; gz_read h, hsat, "mode"; unfold vcExprR; refine vcBinary_i32_eq ?_; rw [hmi, show (BitVec.ofInt 32 7247).toInt = 7247 by decide]
        rcases b1 with rfl | rfl
        · simp only [decide_true, ↓reduceIte]; apply vcBranch_int_ne_zero (by decide)
          unfold vcStmtGen; rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; gz_write_discard h, hsat, "eof"; apply vcCast_i32; refine ⟨vst_int _, fun m1 _ hsat1 hmut1 => ?_⟩
          have heff0 : OSLocalEffect m m os os [(gw.gzBid, 88, 96)] (fun _ => False) (fun _ => False) (fun _ => False) :=
            (OSLocalEffect.refl m os).mono (fun _ _ hc => False.elim (inMutRanges_nil _ _ hc)) (fun _ hc => False.elim (touchesBlock_nil _ hc)) (fun _ hc => hc) (fun _ hc => hc)
          have heff1 := OSLocalEffect.step_range_in heff0 hmut1 (Option.isSome_iff_exists.mpr ⟨_, hgz_blk.choose_spec.1⟩) (by change 88 ≤ 0 + 88; omega) (by change 0 + 88 + 4 ≤ 96; omega)
          rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; gz_write_discard h, hsat1, "past"; apply vcCast_i32; refine ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
          have heff2 := OSLocalEffect.step_range_in heff1 hmut2 (Option.isSome_iff_exists.mpr hsat1.blk_some) (by change 88 ≤ 0 + 92; omega) (by change 0 + 92 + 4 ≤ 96; omega)
          (try dsimp only); rw [exitBlock_same_len]
          exact ⟨0, rfl, rfl, rfl, heff2, hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide), fun _ => hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)⟩
        · simp only [show ¬ ((31153 : Int) = 7247) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
          exact ⟨past, rfl, rfl, rfl, (OSLocalEffect.refl m os).mono (fun _ _ hc => False.elim (inMutRanges_nil _ _ hc)) (fun _ hc => False.elim (touchesBlock_nil _ hc)) (fun _ hc => hc) (fun _ hc => hc), f7, fun hc => by cases hc⟩
      · rintro ⟨r2, stk2, m2, os2⟩ ⟨past1, hstk2, hos2, hregs2, heff2, hpast2, heof2⟩
        dsimp only at hstk2 hos2 hregs2 heff2 hpast2 heof2; subst stk2; subst os2; subst r2
        have hnt2 : ∀ x, x ≠ gw.gzBid → ¬ TouchesBlock [(gw.gzBid, 88, 96)] x := fun x hne ⟨r, hr, hrx⟩ => by simp at hr; subst hr; exact hne hrx.symm
        have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := OSLocalEffect.to_libGlobalsOk hlib heff2 (fun b hm0b _ => ⟨fun ht => by
          have hbg : b = gw.gzBid := Classical.byContradiction fun hne => hnt2 b hne ht; subst hbg; have hn0 := (hfresh gw.gzBid (by simp [GzWitness.ownedList])).1; cases hm0 : m0.blocks gw.gzBid <;> simp [hm0] at hm0b hn0, id, id, fun _ => rfl⟩) (fun _ => rfl)
        have hgz_blk2 : HeapRwBlock m2 gw.gzBid 248 8 := by
          obtain ⟨gzBlk0, hgb0, hgk0, hgp0, hgs0, hga0⟩ := hgz_blk
          by_cases htb : TouchesBlock [(gw.gzBid, 88, 96)] gw.gzBid
          · obtain ⟨blk2, hb2, hm2, _⟩ := heff2.2.2.2.2.2.1 gw.gzBid gzBlk0 hgb0 hgz_ne_err (Or.inl htb) id (fun _ => rfl)
            exact ⟨blk2, hb2, hm2.2.2.2.1.trans hgk0, hm2.2.2.1.trans hgp0, hm2.1.symm ▸ hgs0, hm2.2.1.symm ▸ hga0⟩
          · exact ⟨gzBlk0, (heff2.2.2.2.2.1 gw.gzBid (Option.isSome_iff_exists.mpr ⟨_, hgb0⟩) htb id id hgz_ne_err (fun _ => rfl)).trans hgb0, hgk0, hgp0, hgs0, hga0⟩
        have hpb_eq2 : m2.blocks gw.pathBid = m.blocks gw.pathBid := heff2.2.2.2.2.1 gw.pathBid (Option.isSome_iff_exists.mpr ⟨_, hpb_m⟩) (hnt2 _ hpath_ne_gz) id id (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.pathBid (by simp [GzWitness.ownedList])).2) (fun _ => rfl)
        have hpr2 := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd) (hd : 96 ≤ fd.off ∨ fd.off + fd.sz ≤ 88) => readField?_gz_of_osLocalEffect h heff2 hgz_blk.choose_spec.1 hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => by simp at hr; subst hr; exact hd)
        have herr2 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "err" = some err := by unfold readIntField?; rw [hpr2 "err" _ (by gz_schema_field_tac) (by decide)]; exact f11
        have hmsg2_eq : readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "msg" = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" := hpr2 "msg" _ (by gz_schema_field_tac) (by decide)
        rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
        refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_; try dsimp only [CTy.unqual]; rw [hlu_e]
        refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm, by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
        (try dsimp only); rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
        refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
        rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
        change match Sem.coerceCallArgs m2 (gz_errorCoreSpec h userExt).spec.paramTys (gz_errorCoreSpec h userExt).spec.variadic
            [(.ptr gw.gzBid 0, .ptr gzStateAnonTy), (.int .i32 0, .int .i32), (.int .i32 0, .int .i32)] with
          | some coerced => _ | none => False
        rw [coerceCallArgs_gz_error_ok_null h userExt gw.gzBid, (gz_errorCoreSpec h userExt).pre_eq, (gz_errorCoreSpec h userExt).post_eq]
        refine ⟨⟨hlib2, .ptr gw.gzBid 0, 0, .null, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, hgz_blk2,
          fun b hb => hfresh b (by simp only [List.mem_cons, List.mem_append, GzWitness.ownedList] at hb ⊢; rcases hb with rfl | rfl | hm; exact Or.inl (Or.inl (Or.inl (Or.inl rfl))); exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))); exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hm))))),
          by rw [hpr2 "path" _ (by gz_schema_field_tac) (by decide)]; exact hpath_f, ⟨pblk, hpb_eq2.trans hpb_m, hpk_m, hpp_m, plen, by rwa [strlenAt_of_blocks_eq hpb_eq2]⟩,
          ⟨err, herr2, ?_⟩, hpath_ne_gz, hmb_ne, Or.inl rfl, fun _ hc => by cases hc⟩, ?_⟩
        · cases hmg : gw.msg? with
          | none => rw [hmg] at hmsg_m; rw [hmsg2_eq]; exact Or.inl hmsg_m
          | some mb => rw [hmg] at hmsg_m; obtain ⟨ml, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg_m
                       have hmb_eq2 := heff2.2.2.2.2.1 mb (Option.isSome_iff_exists.mpr ⟨_, hmb⟩) (hnt2 mb (hmb_ne mb hmg).1) id id (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh mb (by simp [GzWitness.ownedList, hmg])).2) (fun _ => rfl)
                       exact ⟨b2.1 (by simp [hmg]), hmsg2_eq.trans hmf, mblk, hmb_eq2.trans hmb, hmk, hmp, ml, by rwa [strlenAt_of_blocks_eq hmb_eq2]⟩
        · rintro _ m3 os3 ⟨rfl, hos3, _, _, _, gbe, _, mbe?, mbe'?, hargs_e, hst_e, _, heff_e, hnull_e, hmn_e, hfr_e, _, herr_e⟩
          subst os3; injection hargs_e with h1 hr1; subst h1; injection hst_e with hgb; subst hgb; injection hr1 with h2 hr2; cases h2; injection hr2 with h3 _; subst h3
          obtain ⟨hmbe'_none, _⟩ := hnull_e rfl; subst hmbe'_none
          have hmbe_eq : mbe? = gw.msg? := by
            cases hme : mbe? with
            | none => cases hmg : gw.msg? with | none => rfl | some mb0 => exfalso; rw [hmg] at hmsg_m; exact (hmn_e hme).elim (fun hn => by rw [hmsg2_eq, hmsg_m.choose_spec.2.2] at hn; cases hn) (fun hm4 => by rw [herr2] at hm4; cases hm4; exact b2.1 (by simp [hmg]) rfl)
            | some mb => obtain ⟨hmf2, _, _⟩ := hfr_e mb hme; cases hmg : gw.msg? with
                         | none => exfalso; rw [hmg] at hmsg_m; rw [hmsg2_eq, hmsg_m] at hmf2; cases hmf2
                         | some mb0 => rw [hmg] at hmsg_m; rw [hmsg2_eq, hmsg_m.choose_spec.2.2] at hmf2; cases hmf2; rfl
          subst hmbe_eq
          let mrCl := [(gw.gzBid, 88, 96), (gw.gzBid, 120, 136)]
          have heff3 : OSLocalEffect m m3 os os mrCl (fun _ => False) (fun _ => False) (fun b => gw.msg? = some b) :=
            OSLocalEffect.trans_subrange_free heff2 (heff_e.mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => hc) (fun _ hc => by cases hc))
              (fun r hr => by simp at hr; subst hr; exact ⟨(gw.gzBid, 88, 96), by simp [mrCl], rfl, Nat.le_refl _, Nat.le_refl _⟩)
              (fun r hr => by simp at hr; subst hr; exact ⟨(gw.gzBid, 120, 136), by simp [mrCl], rfl, Nat.le_refl _, Nat.le_refl _⟩)
              (fun x hx => by have hxm : gw.msg? = some x := hx; rw [hxm] at hmsg_m
                              exact ⟨Option.isSome_iff_exists.mpr ⟨_, hmsg_m.choose_spec.1.choose_spec.1⟩, hnt2 x (hmb_ne x hxm).1, by rw [hlib.2.2.errnoBlkEq]; exact (hfresh x (by simp [GzWitness.ownedList, hxm])).2⟩)
          obtain ⟨e3, he3, _, _, hne3, hmsg3⟩ := herr_e; have he3_0 : e3 = 0 := hne3 rfl; subst he3_0
          have hgz_not_msg : ¬ (gw.msg? = some gw.gzBid) := fun hm => (hmb_ne gw.gzBid hm).1 rfl
          have hgz_inv3 : GzStateInv prog.tags gEnv m3 { gw with msg? := none } := by
            have hdisj : ∀ r ∈ mrCl, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧ (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by intro r hr; simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; decide)
            have hpr3 := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd) (hd : ∀ r ∈ mrCl, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) => readField?_gz_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) hf (fun r hr _ => hd r hr)
            have hpr_e := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd) (hd : 136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) => readField?_gz_of_osLocalEffect h heff_e hgz_blk2.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) hf (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
            refine gzStateInv_of_gz_mut (clearMsg := true) (wantN := want) (past' := past1) (skip' := skip) (err' := 0) (xHaveN := xHave) (xPos' := xPos)
              h hlib hinv0 hfresh (heff3.congr_freed fun _ => by simp) rfl (fun r hr => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl) hdisj
              (by unfold readNatField?; rw [hpr3 "want" _ (by gz_schema_field_tac) (fun r hr => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; decide))]; exact f4)
              (by unfold readIntField?; rw [hpr_e "past" _ (by gz_schema_field_tac) (by decide)]; exact hpast2)
              (by unfold readIntField?; rw [hpr3 "skip" _ (by gz_schema_field_tac) (fun r hr => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; decide))]; exact f10)
              he3
              (by unfold readNatField?; rw [readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide) (fun r hr _ => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (rw [sizeofTy_int]; dsimp only; decide))]; exact f12)
              (by unfold readIntField?; rw [readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide) (fun r hr _ => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (rw [sizeofTy_typedef, sizeofTy_int]; dsimp only; decide))]; exact f13)
              (fun hm => by rw [hm] at f1; cases f1; exact ⟨0, by unfold readIntField?; rw [hpr_e "eof" _ (by gz_schema_field_tac) (by decide)]; exact heof2 rfl, Or.inl rfl⟩)
              hmsg3 b3 b4 (fun sz0 hs0 => by rw [f3] at hs0; cases hs0; exact b5) ⟨b6, b7, b8, b9, fun hm => by rw [hm] at f1; cases f1; exact b10 rfl⟩
              (fun hs0 => by rw [f3] at hs0; cases hs0; exact ⟨(hsz0 rfl).2.2.2.1, by unfold readNatField?; rw [readField?_strm_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (fun r hr _ => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; decide))]; exact (hsz0 rfl).2.2.2.2.2.1⟩)
              (fun sz0 hs0 hpos hmr0 => by
                rw [f3] at hs0; cases hs0; have hmeq : mode = 7247 := Option.some.inj (f1.symm.trans hmr0)
                obtain ⟨_, _, outBid0, _, _, outBlk0, _, houtw0, _, _, _, _, _, _, _, hout_m0, _, _, _, _, _, _, _, _, _, _, hrx0⟩ := hread0 ⟨hpos, hmeq⟩
                obtain ⟨hle_xh, hxn_or⟩ := hrx0 rfl
                refine ⟨Or.inl (fun r hr => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; decide)), hle_xh, hxn_or.imp id fun ⟨xo, hxn, h1, h2⟩ ob oblk hob hoblk => by
                  rw [houtw0] at hob; cases hob; rw [hout_m0] at hoblk; cases hoblk
                  exact ⟨xo, by rw [readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide) (fun r hr _ => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (rw [sizeofTy_ptr]; dsimp only; decide))]; exact hxn, h1, h2⟩⟩)
              (fun sz0 hs0 hpos hmw0 => by
                rw [f3] at hs0; cases hs0; have hmeq : mode = 31153 := Option.some.inj (f1.symm.trans hmw0)
                exact ⟨(hwrite0 ⟨hpos, hmeq⟩).2.1, fun r hr => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; decide), fun r hr => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; decide)⟩)
          simp only [SymState.exitBlock, SymState.exitFn, List.length, Nat.sub_self, List.drop, List.take, List.map, hfs]
          refine ⟨rfl, rfl, Or.inr ⟨gw.gzBid, true, fun b => gw.msg? = some b, rfl, OSLocalEffect.ranges_to_block1 (fun r hr => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl) heff3, fun gw2 hbid2 hinv2 => ?_⟩⟩
          cases gzWitness_eq_of_inv hbid2.symm hinv0 hinv2
          exact ⟨hgz_inv3, fun _ hmb => gw_msg_owned_not_clear hnd hmb,
            gzStrmMsgSafe_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg rfl
              (fun r hr _ => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; omega)),
            gzRest_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg rfl
              (fun r hr _ => by simp only [mrCl, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; omega))⟩
  refine gzFileMut_to_contractSafe (gzFileMutSpec specs gzlibTU_fn_gzclearerr h.prog_fns_gzclearerr (fun q hq => by simp only [gzlibTU_fn_gzclearerr, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl) (Or.inr ⟨rfl, fun _ h => h⟩) hvc)
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzclearerr rfl (fun q hq => by simp only [gzlibTU_fn_gzclearerr, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (fun v _ _ args hcp _ => by cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨f, [], rfl, hcp, rfl⟩)
    (fun v _ _ _ args ret hcp hr => by subst hr; cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact ⟨.void, rfl, by simp [gzclearerr_contract]⟩)

private theorem writeVal_i32_of_typedCell {tags : TypeEnv} {m : Mem} {os : OSState} {eb : BlockId} {eoff : Int64} {bv : BitVec 32}
    (htc : TypedCell tags m (.ptr eb eoff) (.int .i32)) :
    ∃ m1, Sem.writeVal m eb eoff (.int .i32) (.int .i32 bv) = some m1 ∧
      OSLocalEffect m m1 os os [] (fun b => b = eb) (fun _ => False) (fun _ => False) ∧ (∀ b, b ≠ eb → m1.blocks b = m.blocks b) := by
  obtain ⟨_, _, eblk, hpeq, heb, heperm, hinb, hal⟩ := htc; cases hpeq
  obtain ⟨m1, hm1, ⟨bs, hbs_len, hwb⟩, _⟩ := writeVal_scalar_some (tags := tags) (ty := .int .i32) rfl heb heperm hinb hal (vst_int (k := .i32) bv)
  have hblk1 := writeBytes_blocks_eq heb hwb
  have hsz4 : sizeofTy tags (.int .i32) = 4 := by rw [sizeofTy_int]; decide
  have hoff_nat : eoff.toInt = (eoff.toInt.toNat : Int) := by have := (inBounds_iff.mp hinb).1; omega
  have hmut : MemMutRange m m1 eb eoff.toInt.toNat (eoff.toInt.toNat + 4) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) hoff_nat (Nat.le_refl _) (by rw [hbs_len, hsz4]; exact Nat.le_refl _)
      (fun blk0 hb0 => by rw [heb, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk1, ⟨BlockMetaEq.refl eblk, fun _ => rfl⟩⟩)
  have heff : OSLocalEffect m m1 os os [(eb, eoff.toInt.toNat, eoff.toInt.toNat + 4)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_in ((OSLocalEffect.refl m os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)) hmut (Option.isSome_iff_exists.mpr ⟨_, heb⟩) (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨m1, hm1, OSLocalEffect.ranges_to_block1 (fun r hr => by simp at hr; subst hr; rfl) heff, hmut.2.1⟩

theorem gzerror_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzerror_contract := by
  let Pre : Mem → OSState → List Val → Prop := fun m os args => LibGlobalsOk prog gEnv m0 os0 m os ∧
    ∃ file errnum, args = [file, errnum] ∧ OptTypedCell prog.tags m errnum (.int .i32) ∧
      (file = .null ∨ ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧ GzStateInv prog.tags gEnv m gw ∧ DisjointFrom errnum (fun b => b ∈ gw.ownedList))
  let Post : Mem → OSState → List Val → Val → Mem → OSState → Prop := fun m os args ret m' os' =>
    os'.strerrorBlk = os.strerrorBlk ∧
    (ret = .null ∨ ∃ b o len, ret = .ptr b o ∧ m'.strlenAt b o = some len ∧ ∀ blk, m'.blocks b = some blk → blk.kind ≠ .stack) ∧
    (OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∨
     ∃ eb eoff, args[1]? = some (.ptr eb eoff) ∧ OSLocalEffect m m' os os' [] (fun b => b = eb) (fun _ => False) (fun _ => False))
  have hvc : vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzlibTU_fn_gzerror (annotateCStmt {} gzlibTU_fn_gzerror.body) Pre Post := by
    rw [vcFn_nonVoid (ty := .ptr (.const_ (.int .i8))) rfl rfl rfl]
    rintro m os _ _ _ ⟨hlib, file, errnum, rfl, htc, hfile⟩
    change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzerror" ++ prog.globalEnv) _ _ _ _
    rw [h.prog_fnStatics_gzerror, List.nil_append]; dsimp only [gzlibTU_fn_gzerror, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
    simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
    have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
    gz_file_entry hfn_ne
    rcases hfile with rfl | ⟨gw, rfl, hgz_inv, herr_disj⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_); unfold vcStmtGen; unfold vcExprR; refine vcReturn_zero_ptr rfl ?_; dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact ⟨rfl, Or.inl rfl, Or.inl (OSLocalEffect.refl m os)⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
      gz_assign_state
      rcases hgz_inv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, hmsg_m, mode, _, _, _, _, _, _, _, _, _, err, _, _, f1, _, _, _, _, _, _, _, _, _, f11, _, _, b1, _⟩
      have hok_g := gzStateLayoutOK_of_init h
      have hmsgV : ∃ mv, readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some mv ∧
          (mv = .null ∨ ∃ mb mlen, mv = .ptr mb 0 ∧ m.strlenAt mb 0 = some mlen ∧ mb ∈ gw.ownedList ∧
            ∀ blk, m.blocks mb = some blk → blk.kind ≠ .stack) := by
        cases hmg : gw.msg? with
        | none => rw [hmg] at hmsg_m; exact ⟨.null, hmsg_m, Or.inl rfl⟩
        | some mb =>
          rw [hmg] at hmsg_m
          obtain ⟨mlen, ⟨mblk, hmb, hmk, _, _, _⟩, hsl, hmf⟩ := hmsg_m
          exact ⟨.ptr mb 0, hmf, Or.inr ⟨mb, mlen, rfl, hsl, by simp [GzWitness.ownedList, hmg],
            fun blk hblk => by rw [hmb] at hblk; cases hblk; rw [hmk]; intro hc; cases hc⟩⟩
      obtain ⟨mv, hmv_f, hmv_shape⟩ := hmsgV
      have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true (((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "err" (.int .i32 (BitVec.ofInt 32 err))).set "msg" mv) :=
        (((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
          (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2).withField
          (by gz_schema_field_tac) (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hmv_f)
      have hei : (BitVec.ofInt 32 err).toInt = err := by obtain ⟨h1, h2, _⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [vcStmtListGen_cons_mk]
      refine vcStmt_if_bad_mode h rfl hsat (by vc_field_vals_tac) b1 ?_
      -- `if (errnum != NULL) *errnum = state->err;`
      let J_err : SymState → Prop := fun s1 => s1.stack = [] ∧ s1.os = os ∧
        s1.regs = [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("errnum", errnum, .ptr (.int .i32)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] ∧
        (∀ b ∈ gw.ownedList, s1.mem.blocks b = m.blocks b) ∧
        (OSLocalEffect m s1.mem os os [] (fun _ => False) (fun _ => False) (fun _ => False) ∨
         ∃ eb eoff, errnum = .ptr eb eoff ∧ OSLocalEffect m s1.mem os os [] (fun b => b = eb) (fun _ => False) (fun _ => False))
      refine vcStmtListGen_split1 J_err (by intro _; rfl) (by intro _; rfl) ?_ ?_
      · unfold vcStmtGen; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
        rcases htc with rfl | htc_cell
        · refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR; refine vcBinary_ptr_ne_null rfl rfl (vcBranch_int_eq_zero rfl ⟨rfl, rfl, rfl, fun _ _ => rfl, Or.inl (OSLocalEffect.refl m os)⟩)
        · obtain ⟨eb, eoff, eblk, rfl, heb, heperm, hinb, hal⟩ := htc_cell
          have heb_not_own : eb ∉ gw.ownedList := herr_disj eb rfl
          refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR; refine vcBinary_ptr_ne_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
          unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprL; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
          refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; dsimp only [CTy.decay, CTy.unqual, isAggTy, Bool.false_eq_true, ↓reduceIte]
          gz_read h, hsat, "err"; unfold vcAssignPlaceFinish; refine ⟨⟨eblk, heb⟩, (fun _ hp => by cases hp), ?_⟩
          dsimp only [Sem.assignOpToBin?]; apply vcCast_i32; refine ⟨vst_int _, ?_⟩
          obtain ⟨m1, hwr1, heff1, hoth1⟩ := writeVal_i32_of_typedCell (os := os) (bv := BitVec.ofInt 32 err) ⟨eb, eoff, eblk, rfl, heb, heperm, hinb, hal⟩
          rw [hwr1]; exact ⟨rfl, rfl, rfl, fun b hb => hoth1 b (fun heq => heb_not_own (heq ▸ hb)), Or.inr ⟨eb, eoff, rfl, heff1⟩⟩
      · rintro ⟨r1, stk1, m1, os1⟩ ⟨hstk1, hos1, hregs1, hown1, heff1_or⟩
        dsimp only at hstk1 hos1 hregs1 hown1 heff1_or; subst stk1; subst os1; subst r1
        have hsat1 := hsat.of_blocks_eq (hown1 gw.gzBid (by simp [GzWitness.ownedList]))
        have hret_str : ∀ {regs : RegEnv} (sLit : String) (hsz : sLit.utf8ByteSize + 1 < ptrDiffLimit)
            (hnonnul : ∀ i < sLit.utf8ByteSize, (sLit.toUTF8[i]?).getD 0 ≠ 0)
            (hend : (sLit.toUTF8[sLit.utf8ByteSize]?).getD 0 = 0),
            vcExprR prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts prog.globalEnv { regs := regs, stack := [], mem := m1, os := os } [] [] (.strLit sLit)
              (fun v _ s2 _ _ => if (CTy.ptr (.const_ (.int .i8))).isVoid = true then Post m os [.ptr gw.gzBid 0, errnum] .void s2.exitFn s2.os else vcCast s2.mem (.ptr (.const_ (.int .i8))) v fun cv _ => Post m os [.ptr gw.gzBid 0, errnum] cv s2.exitFn s2.os) := fun sLit hsz hnonnul hend => by
          rw [vcExprR_strLit_mk]; unfold vcStrLit; dsimp only
          refine ⟨hsz, fun sb hle_sb baseSb => ?_⟩; apply vcReturn_ptr_ptr
          obtain ⟨hro, ⟨_, _, slen, hptr_s, hsl_s⟩⟩ := allocAt_strLit_cString hle_sb (base := baseSb) hsz hnonnul hend
          injection hptr_s with hsb_eq ho_eq; subst hsb_eq ho_eq
          dsimp only [SymState.exitFn, List.map]; rw [hfs]
          refine ⟨rfl, Or.inr ⟨sb, 0, slen, rfl, hsl_s, fun blk hblk => ?_⟩,
            heff1_or.imp (fun he => OSLocalEffect.step_roExt_same he hro) (fun ⟨eb, eo, r, he⟩ => ⟨eb, eo, congrArg (Option.some (α := Val)) r, OSLocalEffect.step_roExt_same he hro⟩)⟩
          rw [allocAt_blocks_eq] at hblk; cases hblk; intro hc; cases hc
        rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; gz_read h, hsat1, "err"
        refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_eq ?_)
        rw [hei, show (BitVec.ofInt 32 (-4)).toInt = -4 by decide]
        by_cases hem4 : err = -4
        · simp only [hem4, decide_true, ↓reduceIte]; apply vcBranch_int_ne_zero (by decide); exact hret_str "out of memory" (by decide) (by decide) (by decide)
        · simp only [hem4, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
          unfold vcExprR; unfold vcExprR; unfold vcExprR; gz_read h, hsat1, "msg"; unfold vcExprR
          rcases hmv_shape with rfl | ⟨mb, mlen, rfl, hsl, hmb_own, hmb_nstk⟩
          · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (hret_str "" (by decide) (by decide) (by decide)))
          · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_); gz_read h, hsat1, "msg"; apply vcReturn_ptr_ptr; dsimp only [SymState.exitFn, List.map]; rw [hfs]
            have hmb_eq := hown1 mb hmb_own
            exact ⟨rfl, Or.inr ⟨mb, 0, mlen, rfl, by rwa [strlenAt_of_blocks_eq hmb_eq], fun blk hblk => hmb_nstk blk (hmb_eq.symm.trans hblk)⟩,
              heff1_or.imp id fun ⟨eb, eo, r, he⟩ => ⟨eb, eo, congrArg (Option.some (α := Val)) r, he⟩⟩
  let fspec := FrozenCallSpec.of_vcFn_osLocalEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzlibTU_fn_gzerror (annotateCStmt {} gzlibTU_fn_gzerror.body) Pre Post h.prog_fns_gzerror (erase_annotateCStmt {} _)
    (fun q hq => by simp only [gzlibTU_fn_gzerror, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl) (Or.inl rfl) (fun hp => hp.1)
    (fun hslot hp ⟨hstr, _, hdisj⟩ => by
      rcases hdisj with he | ⟨eb, eo, h1, he⟩
      · exact ⟨[], fun _ => False, fun _ => False, fun _ => False, he, hstr, fun _ _ => ⟨fun ht => False.elim (touchesBlock_nil _ ht), id⟩⟩
      · rcases hp with ⟨_, f, en, rfl, htc, _⟩; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
        rcases htc with hc | ⟨_, _, _, hpe, heb, _⟩; cases hc; cases hpe
        exact ⟨[], fun b => b = eb, fun _ => False, fun _ => False, he, hstr, fun x hx => ⟨fun ht => False.elim (touchesBlock_nil _ ht), fun heq => hslot.not_mem_of_some heb (heq ▸ hx)⟩⟩)
    (fun hle hblks ⟨hstr, hr, hd⟩ => ⟨hstr, hr.imp id fun ⟨b, o, l, r, hsl, hns⟩ =>
      ⟨b, o, l, r, by rw [strlenAt_of_blocks_eq (hblks b)]; exact hsl, fun blk hblk => hns blk ((hblks b).symm.trans hblk)⟩,
      hd.imp (fun he => he.post_ext hle hblks) (fun ⟨eb, eo, h1, he⟩ => ⟨eb, eo, h1, he.post_ext hle hblks⟩)⟩)
    (fun hslot ⟨hlib, f, en, hargs, htc, hf⟩ => ⟨hslot.libGlobalsOk hlib, f, en, hargs, htc.imp id fun ⟨eb, eo, blk, r, heb, hp, hi, ha⟩ => ⟨eb, eo, blk, r, (hslot.agree eb (hslot.not_mem_of_some heb)).trans heb, hp, hi, ha⟩,
      hf.imp id fun ⟨gw, r, hi, hd⟩ => ⟨gw, r, GzStateInv.congr_blocks (fun b hb => hslot.agree b (hslot.not_mem_of_some (hi.owned_heap b hb).choose_spec.1)) (fun b _ hbm _ _ => hslot.agree b (hslot.not_mem_of_some hbm)) hi, hd⟩⟩)
    (fun hslot hstk _ ⟨hstr, hr, hd⟩ => ⟨hstr, hr.imp id fun ⟨b, o, l, r, hsl, hns⟩ => by
      have hb_not : b ∉ _ := fun hm => by
        obtain ⟨sblk, hsb, hsk⟩ := hslot.is_stack b hm
        exact hns sblk (hstk b hm sblk hsb hsk) hsk
      exact ⟨b, o, l, r, by rw [strlenAt_of_blocks_eq (dropBlks_blocks_not_mem _ _ hb_not)]; exact hsl,
        fun blk hblk => hns blk ((dropBlks_blocks_not_mem _ _ hb_not).symm.trans hblk)⟩,
      hd.imp (fun he => he.post_drop hslot (fun _ _ h => h)) (fun ⟨eb, eo, h1, he⟩ => ⟨eb, eo, h1, he.post_drop hslot (fun _ _ h => h)⟩)⟩) hvc
  refine gz_to_contractSafe fspec rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzerror rfl (fun q hq => by simp only [gzlibTU_fn_gzerror, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> trivial)
    (fun v owned m os args hInv hcp _ _ => by
      cases args with | nil => cases hcp | cons f l => cases l with | nil => cases hcp | cons en l2 => cases l2 with | cons _ _ => cases hcp | nil =>
      obtain ⟨hrdy, htc, hdisj⟩ := hcp
      refine ⟨hInv.toLibGlobalsOk, f, en, rfl, htc, ?_⟩
      rcases hrdy with rfl | ⟨⟨gb, rfl⟩, ⟨gb', hpb, hhas⟩⟩; exact Or.inl rfl
      injection hpb with hgb; subst hgb; obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hgw_inv, hgw_own, _⟩ := hInv.lookup_gz hhas
      exact Or.inr ⟨gw, hbid ▸ rfl, hgw_inv, fun b hb hm => hdisj b hb (hgw_own b hm)⟩)
    (fun v owned m os args ret m' os' hInv hcp _ hdo hmod_stream ⟨hstr, hr, hdisj⟩ => by
      cases args with | nil => cases hcp | cons f l => cases l with | nil => cases hcp | cons en l2 => cases l2 with | cons _ _ => cases hcp | nil =>
      obtain ⟨_, htc, hdisj_own⟩ := hcp
      have hcast : Sem.castVal m' (.ptr (.const_ (.int .i8))) ret = some ret := by rcases hr with rfl | ⟨b, o, _, rfl, _⟩ <;> rfl
      have hopt : OptCString m' ret := hr.imp id fun ⟨b, o, l, r, hsl, _⟩ => ⟨b, o, l, r, hsl⟩
      rcases hdisj with heff | ⟨eb, eo, h1, heff⟩
      · exact ⟨ret, hcast, [], fun _ => False, fun _ => False, fun _ => False, owned, v, heff,
          fun _ _ hm => hm.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim),
          fun _ hf => False.elim hf, fun _ ho => Or.inl ho, ⟨rfl, hopt⟩, hInv.os_ro heff hstr⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
        rcases htc with hc | ⟨_, _, eblk, hpe, heb, heperm, _, _⟩; cases hc; cases hpe
        have hmod_eb : gzerror_contract.modSet prog.tags owned v m [f, .ptr eb eo] eb := by simp [gzerror_contract, writes, PtrBlock]
        have hnot_str : ∀ key k, (key, k) ∈ v.streams → key.1 ≠ eb := fun key k hmem heq => by
          have hms := (hmod_stream key k hmem (heq ▸ hmod_eb)).1
          simp [gzerror_contract, gzlibTU_fn_gzerror, CTy.unqual] at hms
        have hInv' := hInv.update_caller_cell heff hstr ⟨eblk, heb, heperm⟩ (hdisj_own eb rfl) hnot_str
          (fun he => hdo (.ptr eb eo) (by simp) eb rfl (Or.inl he))
        exact ⟨ret, hcast, [], fun b => b = eb, fun _ => False, fun _ => False, owned, v, heff,
          fun b _ hm => hm.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim (fun heq => Or.inr (Or.inr (Or.inl (heq ▸ hmod_eb)))) False.elim),
          fun _ hf => False.elim hf, fun _ ho => Or.inl ho, ⟨rfl, hopt⟩, hInv'⟩)

theorem gzrewind_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzrewind_contract :=
  gz_to_contractSafe (gzrewindSpec h userExt) rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzrewind rfl (fun q hq => by simp only [gzlibTU_fn_gzrewind, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (fun v _ m os args hInv hcp _ _ => by cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil => exact hInv.toGzFilePre hcp rfl)
    (fun v owned m os args ret m' os' hInv hcp _ _ _ ⟨⟨r, hr⟩, hstr, hdisj⟩ => by
      subst hr; cases args with | nil => cases hcp | cons f l => cases l with | cons _ _ => cases hcp | nil =>
      rcases hdisj with ⟨_, heff⟩ | ⟨_, gb, fr, hargs, heff, hall⟩
      · exact ⟨.int .i32 r, castVal_i32_eq _ r, [], fun _ => False, fun _ => False, fun _ => False, owned, v, heff, fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim),
          fun _ hf => False.elim hf, fun _ h => Or.inl h, by simp [gzrewind_contract], hInv.os_ro heff hstr⟩
      · injection hargs with hf _; subst hf; rcases hcp with hc | ⟨_, ⟨gb', hpb, hhas⟩⟩; cases hc; injection hpb with hgb; subst hgb
        obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hgw_inv, hgw_own, _⟩ := hInv.lookup_gz hhas
        have hupd : ∀ gw0, gw0.gzBid = gb → GzStateInv prog.tags gEnv m gw0 → ({ gw with msg? := none }).gzBid = gw0.gzBid ∧ (∀ b ∈ ({ gw with msg? := none } : GzWitness).ownedList, b ∈ gw0.ownedList) ∧ GzStateInv prog.tags gEnv m' { gw with msg? := none } ∧ (∀ b, fr b → b ∈ gw0.ownedList ∧ b ∉ ({ gw with msg? := none } : GzWitness).ownedList) := by
          intro gw0 hb0 hi0; cases gzWitness_eq_of_inv (hbid.trans hb0.symm) hgw_inv hi0; obtain ⟨hi', hfr, _⟩ := hall gw hbid hgw_inv
          exact ⟨rfl, fun b hb => gw_clear_msg_owned_sub hb,
            hi', fun b hfb => gw_msg_owned_not_clear hgw_inv.1 ((hfr b).mp hfb)⟩
        obtain ⟨owned', _, hownf, hInv'⟩ := hInv.update_gz hhas { gw with msg? := none } hupd heff hstr (hall gw hbid hgw_inv).2.2.2.2.2.2.1 (hall gw hbid hgw_inv).2.2.2.2.2.2.2
        exact ⟨.int .i32 r, castVal_i32_eq _ r, [], fun b => b = gb, fun _ => False, fr, owned', v, heff,
          fun b _ hm => hm.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim (fun he => Or.inl (he ▸ hgw_own gb (hbid ▸ by simp [GzWitness.ownedList]))) (fun hfb => Or.inl (hgw_own b (by simp [GzWitness.ownedList, ((hall gw hbid hgw_inv).2.1 b).mp hfb])))),
          fun _ hf => False.elim hf, hownf, by simp [gzrewind_contract], hInv'⟩)

theorem gzseek64_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzseek64_contract :=
  gzFileMut_to_contractSafe (gzseek64Spec h userExt) rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzseek64 rfl
    (fun q hq => by simp only [gzlibTU_fn_gzseek64, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> trivial)
    (fun v _ _ args hcp _ => by
      dsimp only [gzseek64_contract] at hcp; split at hcp
      · rename_i f off wh _; exact ⟨f, [.int .i64 off, .int .i32 wh], rfl, hcp, ⟨off, wh, rfl⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzseek64_contract] at hcp; split at hcp
      · exact ⟨.int .i64 r, castVal_typedef_i64_eq _ _ r, by simp [gzseek64_contract]⟩
      · exact False.elim hcp)

theorem gzseek_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzseek_contract := by
  let specs : SpecEnv prog zlibPointerConfig (zlibExt userExt) := SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) (gzseek64Spec h userExt).spec
  have hvc : vcFn prog zlibPointerConfig specs gzlibTU_fn_gzseek (annotateCStmt {} gzlibTU_fn_gzseek.body)
      (GzFilePre prog gEnv m0 os0 (fun rest => ∃ (off : BitVec 64) (wh : BitVec 32), rest = [.int .i64 off, .int .i32 wh]))
      (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) := by
    rw [vcFn_nonVoid (ty := .typedef "z_off_t" (.int .i64)) rfl rfl rfl]
    rintro m os _ _ _ ⟨hlib, file, _, rfl, ⟨off0, wh0, rfl⟩, hfile⟩
    have hp' : GzFilePre prog gEnv m0 os0 (fun rest => ∃ (off : BitVec 64) (wh : BitVec 32), rest = [.int .i64 off, .int .i32 wh]) m os [file, .int .i64 off0, .int .i32 wh0] :=
      ⟨hlib, file, [.int .i64 off0, .int .i32 wh0], rfl, ⟨off0, wh0, rfl⟩, hfile⟩
    change vcStmt prog zlibPointerConfig specs (prog.fnStatics "gzseek" ++ prog.globalEnv) _ _ _ _
    rw [h.prog_fnStatics_gzseek, List.nil_append]; dsimp only [gzlibTU_fn_gzseek, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
    simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    gz_step_ret_call; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gzseek64 ?_
    have hlu : specs "gzseek64" = some (gzseek64Spec h userExt).spec := (gzseek64Spec h userExt).insert_lookup _
    try dsimp only [CTy.unqual, SpecEnv.toContracts]; rw [hlu]; dsimp only [Option.map_some, CallSpec.toCallContract]
    refine ⟨(gzseek64Spec h userExt).sym_eq, (gzseek64Spec h userExt).retTy_eq.symm, by rw [(gzseek64Spec h userExt).paramTys_eq], (gzseek64Spec h userExt).variadic_eq.symm, ?_⟩
    have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
    unfold vcCallArgs; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, hfn_ne, ?_⟩
    unfold vcCallArgs; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, vcCast_i64 rfl ?_⟩
    unfold vcCallArgs; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcCallArgs
    have hco : Sem.coerceCallArgs m (gzseek64Spec h userExt).spec.paramTys (gzseek64Spec h userExt).spec.variadic
        [(file, .ptr (.structTy "gzFile_s")), (.int .i64 off0, .typedef "z_off64_t" (.int .i64)), (.int .i32 wh0, .int .i32)] = some [file, .int .i64 off0, .int .i32 wh0] := by
      rw [(gzseek64Spec h userExt).paramTys_eq, (gzseek64Spec h userExt).variadic_eq]
      rcases hfile with rfl | ⟨_, rfl, _⟩ <;>
        simp [gzlibTU_fn_gzseek64, Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure, BitVec.ofInt_toInt]
    change match Sem.coerceCallArgs m (gzseek64Spec h userExt).spec.paramTys (gzseek64Spec h userExt).spec.variadic
        [(file, .ptr (.structTy "gzFile_s")), (.int .i64 off0, .typedef "z_off64_t" (.int .i64)), (.int .i32 wh0, .int .i32)] with
      | some coerced => _ | none => False
    rw [hco, (gzseek64Spec h userExt).pre_eq, (gzseek64Spec h userExt).post_eq]
    refine ⟨hp', fun rv m1 os1 ⟨⟨r, hr⟩, hstr, hdisj⟩ => ?_⟩; subst hr
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, decide_true, ↓reduceIte, vcDiscardAssignStepCont_some, Sem.assignOpToBin?, List.not_mem_nil, not_false_eq_true, eq_self, true_and]
    apply vcCast_i64 rfl; refine ⟨vst_int _, vcBindVal_i64 fun v _ => ?_⟩
    dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    exact gzOff64Wrap_ret_vc rfl ⟨⟨v, rfl⟩, hstr, hdisj⟩
  exact gzFileMut_to_contractSafe (gzFileMutSpec specs gzlibTU_fn_gzseek h.prog_fns_gzseek (fun q hq => by simp only [gzlibTU_fn_gzseek, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl) (Or.inl rfl) hvc)
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzseek rfl (fun q hq => by simp only [gzlibTU_fn_gzseek, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> trivial)
    (fun v _ _ args hcp _ => by
      dsimp only [gzseek_contract] at hcp; split at hcp
      · rename_i f off wh _; exact ⟨f, [.int .i64 off, .int .i32 wh], rfl, hcp, ⟨off, wh, rfl⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzseek_contract] at hcp; split at hcp
      · exact ⟨.int .i64 r, castVal_typedef_i64_eq _ _ r, by simp [gzseek_contract]⟩
      · exact False.elim hcp)

noncomputable def frozenGzlibSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    FrozenGzlibSpecs prog gEnv m0 os0 userWrite userExt where
  gzopen_safe := gzopen_safe h
  gzopen64_safe := gzopen64_safe h
  gzdopen_safe := gzdopen_safe h
  gzbuffer_safe := gzbuffer_safe h
  gzrewind_safe := gzrewind_safe h
  gzseek64_safe := gzseek64_safe h
  gzseek_safe := gzseek_safe h
  gztell64_safe := gztell64_safe h
  gztell_safe := gztell_safe h
  gzoffset64_safe := gzoffset64_safe h
  gzoffset_safe := gzoffset_safe h
  gzeof_safe := gzeof_safe h
  gzerror_safe := gzerror_safe h
  gzclearerr_safe := gzclearerr_safe h
  gz_open := gz_openSpec h userExt
  gz_reset := gz_resetSpec h userExt
  gz_error := gz_errorSpec h userExt
  gz_intmax := gz_intmaxSpec h userExt

end Zlib.Proof
