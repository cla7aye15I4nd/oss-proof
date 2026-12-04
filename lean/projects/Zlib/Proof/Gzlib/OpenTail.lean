import Zlib.Proof.Gzlib.Seek

/-! # `ContractSafe` Bridges & `gz_open` Tail Proofs (`Zlib.Proof.GzlibOpenTail`) -/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

theorem strlenAt_step {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {len : Nat} (h : m.strlenAt b off = some len) :
    ∃ (blk : Block) (u : UInt8), m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat + len < blk.size ∧
      Sem.readVal tags m b off (.const_ (.int .i8)) = some (.int .i8 (BitVec.ofNat 8 u.toNat)) ∧
      (len = 0 ↔ u = 0) ∧ (u ≠ 0 → m.strlenAt b (Int64.ofInt (off.toInt + 1)) = some (len - 1)) := by
  obtain ⟨blk, hb, h0, hlt, _⟩ := strlenAt_spec h
  have h1 := h; unfold Mem.strlenAt at h1; rw [hb] at h1; dsimp only [Bind.bind, Option.bind] at h1
  have hle_sz : off.toInt.toNat ≤ blk.size := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  have hcond : (0 ≤ off.toInt && off.toInt.toNat ≤ blk.size) = true := by rw [decide_eq_true h0, decide_eq_true hle_sz]; rfl
  rw [hcond] at h1
  change Mem.strlenAt.go blk off.toInt.toNat off.toInt.toNat = some len at h1
  rw [Mem.strlenAt.go] at h1
  split at h1
  · cases hcb : blk.bytes off.toInt.toNat with
    | undef | ptrFrag _ _ _ | fnFrag _ _ => rw [hcb] at h1; cases h1
    | byte u =>
      rw [hcb] at h1
      have hrv : Sem.readVal tags m b off (.const_ (.int .i8)) = some (.int .i8 (BitVec.ofNat 8 u.toNat)) := by
        have hinb1 : Mem.inBounds blk off 1 = true := inBounds_iff.mpr ⟨h0, by change off.toInt.toNat + 1 ≤ blk.size; omega⟩
        have hrb : m.readBytes b off 1 = some [.byte u] := by
          rw [readBytes_of_bounds hb hinb1]
          simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, hcb]
        have hal1 : Mem.isAligned blk off 1 = true := by simp [Mem.isAligned, h0, Nat.mod_one]
        unfold Sem.readVal
        simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, hb, hal1, guard_true, hrb,
          Mem.decodeInt, IntKind.bits, List.length_cons, List.length_nil, beq_self_eq_true,
          Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or, Bind.bind, Option.bind, Pure.pure]
      by_cases hu : u = 0
      · subst hu
        change some (off.toInt.toNat - off.toInt.toNat) = some len at h1
        rw [Nat.sub_self] at h1; injection h1 with h1
        exact ⟨blk, 0, hb, h0, hlt, hrv, ⟨fun _ => rfl, fun _ => h1.symm⟩, fun hne => False.elim (hne rfl)⟩
      · have hgo : Mem.strlenAt.go blk off.toInt.toNat (off.toInt.toNat + 1) = some len := by
          cases u with | ofBitVec bv => split at h1; (rename_i heq; exact False.elim (hu (by cases heq; rfl))); exact h1; cases h1
        have hlen_pos : 0 < len := by
          have hrec : ∀ k i l, blk.size - i = k → off.toInt.toNat < i → Mem.strlenAt.go blk off.toInt.toNat i = some l → 0 < l := fun k => by
            induction k with
            | zero => intro i l hk _ hg; rw [Mem.strlenAt.go] at hg; split at hg; omega; cases hg
            | succ k ih => intro i l hk hgt hg; rw [Mem.strlenAt.go] at hg; split at hg
                           · cases hbi : blk.bytes i with
                             | byte v => rw [hbi] at hg; split at hg; (cases hg; omega); exact ih (i + 1) l (by omega) (by omega) hg; cases hg
                             | _ => rw [hbi] at hg; cases hg
                           · omega
          exact hrec (blk.size - (off.toInt.toNat + 1)) (off.toInt.toNat + 1) len rfl (by omega) hgo
        have hshift : ∀ k i l, blk.size - i = k → off.toInt.toNat + 1 ≤ i → Mem.strlenAt.go blk off.toInt.toNat i = some l → Mem.strlenAt.go blk (off.toInt.toNat + 1) i = some (l - 1) := fun k => by
          induction k with
          | zero => intro i l hk _ hg; rw [Mem.strlenAt.go] at hg; split at hg; omega; cases hg
          | succ k ih => intro i l hk hge hg
                         rw [Mem.strlenAt.go] at hg ⊢; split at hg
                         · rename_i hi_lt; simp only [hi_lt, ↓reduceDIte]
                           cases hbi : blk.bytes i with
                           | byte v => rw [hbi] at hg; split at hg; (cases hg; rw [Nat.sub_add_eq]); exact ih (i + 1) l (by omega) (by omega) hg; cases hg
                           | _ => rw [hbi] at hg; cases hg
                         · omega
        have hoff1 : (Int64.ofInt (off.toInt + 1)).toInt = off.toInt + 1 := by
          have hlt_lim := Nat.lt_of_le_of_lt (by omega : off.toInt.toNat + 1 ≤ blk.size) blk.sizeLt
          have hlim : ptrDiffLimit = 2 ^ 63 := rfl; change (BitVec.ofInt 64 (off.toInt + 1)).toInt = off.toInt + 1
          rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        have hnat1 : (Int64.ofInt (off.toInt + 1)).toInt.toNat = off.toInt.toNat + 1 := by rw [hoff1]; omega
        refine ⟨blk, u, hb, h0, hlt, hrv, ⟨fun hz => by omega, fun hz => False.elim (hu hz)⟩, fun _ => ?_⟩
        have hc1 : (0 ≤ (Int64.ofInt (off.toInt + 1)).toInt && (Int64.ofInt (off.toInt + 1)).toInt.toNat ≤ blk.size) = true := by
          rw [hnat1, hoff1, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
        unfold Mem.strlenAt; rw [hb]; dsimp only [Bind.bind, Option.bind]; rw [hc1]
        change Mem.strlenAt.go blk (Int64.ofInt (off.toInt + 1)).toInt.toNat (Int64.ofInt (off.toInt + 1)).toInt.toNat = some (len - 1)
        rw [hnat1]; exact hshift (blk.size - (off.toInt.toNat + 1)) (off.toInt.toNat + 1) len rfl (Nat.le_refl _) hgo
  · rename_i hneg; exact False.elim (hneg (by omega))

theorem vcBinary_i8_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp} (hop : op = .ge ∨ op = .le) {u : BitVec 8} {n : Int}
    (hnlo : -2 ^ 31 ≤ n) (hnhi : n < 2 ^ 31) {K : Val → CTy → Prop} (hk : K (.int .i32 (if Sem.cmpOrd op u.toInt n then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i8 u) (.const_ (.int .i8)) (.int .i32 (BitVec.ofInt 32 n)) (.int .i32) K := by
  have hua : IntKind.i8.usualArith IntKind.i32 = .i32 := rfl
  have h1 := BitVec.le_toInt u; have h2 := @BitVec.toInt_lt 8 u
  have hu32 : (BitVec.ofInt 32 u.toInt).toInt = u.toInt := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hn32 : (BitVec.ofInt 32 n).toInt = n := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte]
  rcases hop with rfl | rfl <;>
    (unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
     simp only [IntKind.signed, IntKind.bits, ↓reduceIte, hu32, hn32]; exact ⟨trivial, hk⟩)

theorem vcBinary_i8_sub_48 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {u : BitVec 8} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (BitVec.ofInt 32 u.toInt - BitVec.ofInt 32 48)) (.int .i32)) :
    vcBinary cfg tags m .sub (.int .i8 u) (.const_ (.int .i8)) (.int .i32 (BitVec.ofInt 32 48)) (.int .i32) K := by
  have hua : IntKind.i8.usualArith IntKind.i32 = .i32 := rfl
  have h1 := BitVec.le_toInt u; have h2 := @BitVec.toInt_lt 8 u
  have hu32 : (BitVec.ofInt 32 u.toInt).toInt = u.toInt := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have h48 : (BitVec.ofInt 32 48).toInt = 48 := by decide
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, hu32, h48]
  exact ⟨fun _ => by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega, hk⟩

theorem vcBinary_i32_bit {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp} (hop : op = .bitOr ∨ op = .bitAnd) {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if op = .bitOr then a ||| b else a &&& b)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte]
  rcases hop with rfl | rfl <;>
    (unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
     dsimp only [IntKind.bits] at hk ⊢
     simp only [IntKind.signed, ↓reduceIte, BitVec.ofInt_toInt] at hk ⊢; exact ⟨trivial, hk⟩)

theorem vcBinary_ptr_add1 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hlt : off.toInt.toNat < blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofInt (off.toInt + 1))) (.ptr (.const_ (.int .i8)))) :
    vcBinary cfg tags m .add (.ptr b off) (.ptr (.const_ (.int .i8))) (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K := by
  change match Option.map (·, CTy.ptr (.const_ (.int .i8))) (Sem.evalPtrAdd cfg tags m (.ptr b off) (.const_ (.int .i8)) 1) with
    | some (rv, rt) => K rv rt | none => False
  unfold Sem.evalPtrAdd
  have hnz : ((1 : Int) == 0 && cfg.allowAddZeroAny) = false := by simp
  have hsz1 : (max 1 (sizeofTy tags (.const_ (.int .i8))) : Int) = 1 := by rw [← sizeofTy_unqual]; dsimp only [CTy.unqual]; rw [sizeofTy_int]; decide
  have hg : (0 ≤ off.toInt + 1 && off.toInt + 1 ≤ ↑blk.size) = true := by simp; omega
  simpa only [hnz, Bool.false_eq_true, ↓reduceIte, hb, hsz1, Int.mul_one, bind, Option.bind, guard, hg, pure, Pure.pure, Option.map] using hk

theorem args_map_void_rev_gz (args : List Val) :
    match args.reverse with | [] => args = [] | last :: revInit => revInit.reverse.map (fun v => (v, CTy.void)) ++ [(last, CTy.void)] = args.map (fun v => (v, CTy.void)) := by
  split
  · rename_i hr; have := congrArg List.reverse hr; simpa using this
  · rename_i last revInit hr; have hrev : args = revInit.reverse ++ [last] := by have := congrArg List.reverse hr; simpa using this
    rw [hrev, List.map_append, List.map_singleton]

theorem gz_to_contractSafe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {ext : ExtHandler} {userWrite : BlockSet}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (fspec : FrozenCallSpec prog zlibPointerConfig ext fn Pre Post) {c : FnContract ClientView}
    (hname : fn.name = c.fnName) (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hpreImp : ∀ v owned m os args, ZlibInv prog gEnv m0 os0 v owned m os → c.pre prog.tags owned v m args →
      ArgsWellTyped prog c.paramTys false args → (∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) → Pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os', ZlibInv prog gEnv m0 os0 v owned m os → c.pre prog.tags owned v m args →
      ArgsWellTyped prog c.paramTys false args → (∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      StreamCallGuard prog.tags owned v m c args →
      Post m os args ret m' os' →
      ∃ cv, (if fn.retTy.isVoid = true then cv = .void else Sem.castVal m' fn.retTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v', OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true → (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨ False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧ OwnedFresh m owned owned' ∧ c.post prog.tags owned v m args cv m' v' ∧ ZlibInv prog gEnv m0 os0 v' owned' m' os')
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c := by
  intro v owned m os args s0 hInv hcp hawt hdisj_os hmod_stream hcs
  have hawt' : ArgsWellTyped prog c.paramTys false args := by simpa [hnonvar.1] using hawt
  have hd : Sem.stepDet prog zlibPointerConfig s0 = some (.callFn fspec.spec.sym (CTy.fnPtr fn.retTy (fn.params.map (·.ty)) false)
      (args.map (fun v => (v, CTy.void))) [] .returnVal gEnv [] m os (.stop fn.retTy)) := by
    rw [fspec.sym_eq, hname]; unfold callState at hcs; simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
    have hm := args_map_void_rev_gz args
    cases hr : args.reverse with
    | nil => simp only [hr] at hcs hm; cases hcs; rw [hm]; rfl
    | cons last revInit => simp only [hr] at hcs hm; cases hcs; rw [← hm]; unfold Sem.stepDet; simp only []
  have hco : Sem.coerceCallArgs m fspec.spec.paramTys fspec.spec.variadic (args.map (·, .void)) = some args := by
    rw [fspec.paramTys_eq, fspec.variadic_eq, hnonvar.2]
    exact coerceCallArgs_of_argsWellTyped (by simpa [List.map_map, Function.comp_def] using hptys) (argsWellTyped_to_haveCTy hawt') fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have hq' := hsimple q hq; unfold IsSimpleParamTy at hq'; cases hu : q.ty.unqual <;> simp [hu] at hq' <;> trivial
  let Q : Val → Mem → OSState → Prop := fun cv m' os' => ∃ owned' v', c.post prog.tags owned v m args cv m' v' ∧
    (∀ key k, (key, k) ∈ v.streams →
      (args[0]? ≠ some (.ptr key.1 key.2) ∨
        (match c.paramTys[0]?.map CTy.unqual with | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
      m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
      m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
    ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
    OwnedFresh m owned owned' ∧ OSStepPreserved m os os' ∧
    FramePreserved m m' (fun b => owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨ userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
    NoHeapLeak m m' owned' ∧ (v'.isEmpty → ∀ b, ¬ owned' b)
  have hwp : WPTerm prog zlibPointerConfig ext Q s0 := by
    refine fspec.spec.sound hd (by rw [fspec.retTy_eq, fspec.variadic_eq, hnonvar.2]; rfl) (by rw [fspec.paramTys_eq]) hco
      (by rw [fspec.pre_eq]; exact hpreImp v owned m os args hInv hcp hawt' hdisj_os) fun ret m' os' hpo => ?_
    rw [fspec.post_eq] at hpo
    obtain ⟨cv, hcv, mr, mb, alloced, freed, owned', v', heff, hmut_ok, hown_alloc, hownf, hpost, hInv'⟩ := hpostImp v owned m os args ret m' os' hInv hcp hawt' hdisj_os hmod_stream hpo
    have hmut_widen : ∀ {b},
        (owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨ False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) →
        (owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨ userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) := fun h => by
      rcases h with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · cases h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    have hq : Q cv m' os' := ⟨owned', v', hpost,
      OSLocalEffect.nonTarget_stream_readBytes_eq hInv heff hownf hmut_ok hmod_stream
        (fun _ _ _ _ hm => absurd hm hnotMulti),
      hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
      OSLocalEffect.to_framePreserved heff (fun b hsome hna => ⟨fun htr => hna (hmut_widen (hmut_ok b hsome (Or.inl htr))), fun hmb => hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inl hmb)))),
        fun hfr => hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inr hfr)))), fun herr => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr))))),
        fun hstr => False.elim (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr)))))))⟩) (fun b _ hna ha => hna (Or.inr (Or.inl (hown_alloc b ha)))),
      OSLocalEffect.to_noHeapLeak heff hown_alloc, hInv'.empty_owned⟩
    have hdet_ret : Sem.stepDet prog zlibPointerConfig (.running (.expr (.ret (.rval ret fspec.spec.retTy) []) .returnVal []) gEnv [] m' os' (.stop fn.retTy)) = some (.next (.returned cv m' os')) := by
      unfold Sem.stepDet; dsimp only [bind, Option.bind]
      by_cases hv : fn.retTy.isVoid = true
      · simp only [hv, ↓reduceIte] at hcv; subst hcv; simp only [Sem.Cont.topRetTy, hv, ↓reduceIte, Sem.unwindReturn, freeStack_nil]
      · have hnv := Bool.eq_false_iff.mpr hv; simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hcv; simp only [Sem.Cont.topRetTy, hnv, Bool.false_eq_true, ↓reduceIte, Sem.unwindReturn, hcv, Option.map_some, freeStack_nil]
    exact WPTerm.of_det hdet_ret (.returned hq)
  exact ⟨hwp.safe, fun _ => hwp.terminatesSafely, fun _ _ _ hstar => hwp.post hstar⟩

def GzFileRoPost (retOk : Val → Prop) (m : Mem) (os : OSState) (_ : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  retOk ret ∧ OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∧ os'.strerrorBlk = os.strerrorBlk

noncomputable def gzFileRoSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {extra : List Val → Prop} {retOk : Val → Prop} (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (fn : FnDef)
    (hfn : prog.fns fn.name = some fn) (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true) (hret : fn.retTy.isVoid = false)
    (hvc : vcFn prog zlibPointerConfig specs fn (annotateCStmt {} fn.body) (GzFilePre prog gEnv m0 os0 extra) (GzFileRoPost retOk))
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn (GzFilePre prog gEnv m0 os0 extra) (GzFileRoPost retOk) :=
  FrozenCallSpec.of_vcFn_osLocalEffect specs fn (annotateCStmt {} fn.body) _ _ hfn (erase_annotateCStmt {} _) hsc (Or.inl hret)
    (fun hp => hp.1) (fun _ _ ⟨_, heff, hstr⟩ => ⟨[], fun _ => False, fun _ => False, fun _ => False, heff, hstr, fun _ _ => ⟨fun ht => False.elim (touchesBlock_nil _ ht), id⟩⟩)
    (fun hle hblks ⟨hr, heff, hstr⟩ => ⟨hr, heff.post_ext hle hblks, hstr⟩)
    (fun hslot hp => hp.mono hslot) (fun hslot _ _ ⟨hr, heff, hstr⟩ => ⟨hr, heff.post_drop hslot (fun _ _ h => h), hstr⟩) hvc

theorem gzFileRo_to_contractSafe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler}
    {extra : List Val → Prop} {retOk : Val → Prop} {fn : FnDef} {c : FnContract ClientView}
    (fspec : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn (GzFilePre prog gEnv m0 os0 extra) (GzFileRoPost retOk))
    (hname : fn.name = c.fnName) (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys) (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hpre : ∀ v owned m args, c.pre prog.tags owned v m args → ArgsWellTyped prog c.paramTys false args → ∃ file rest, args = file :: rest ∧ GzReady v file ∧ extra rest)
    (hret : ∀ v owned m m' args ret, c.pre prog.tags owned v m args → retOk ret →
      ∃ cv, (if fn.retTy.isVoid = true then cv = .void else Sem.castVal m' fn.retTy ret = some cv) ∧ c.post prog.tags owned v m args cv m' v)
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c :=
  gz_to_contractSafe fspec hname hnonvar hproto hptys hsimple
    (fun v owned m _ args hInv hcp hawt _ => let ⟨_, _, hargs, hrdy, hex⟩ := hpre v owned m args hcp hawt; hargs ▸ hInv.toGzFilePre hrdy hex)
    (fun v owned m _ args ret m' _ hInv hcp _ _ _ ⟨hrok, heff, hstr⟩ =>
      let ⟨cv, hcv, hcp'⟩ := hret v owned m m' args ret hcp hrok
      ⟨cv, hcv, [], fun _ => False, fun _ => False, fun _ => False, owned, v, heff,
       fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim),
       fun _ hf => False.elim hf, fun _ h => Or.inl h, hcp', hInv.os_ro heff hstr⟩)
    hnotMulti

theorem gzFileMut_to_contractSafe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler}
    {extra : List Val → Prop} {retOk : Val → Prop} {fn : FnDef} {c : FnContract ClientView}
    (fspec : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn (GzFilePre prog gEnv m0 os0 extra) (GzFileMutPost prog gEnv retOk))
    (hname : fn.name = c.fnName) (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys) (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hpre : ∀ v owned m args, c.pre prog.tags owned v m args → ArgsWellTyped prog c.paramTys false args → ∃ file rest, args = file :: rest ∧ GzReady v file ∧ extra rest)
    (hret : ∀ v owned m m' args ret, c.pre prog.tags owned v m args → retOk ret →
      ∃ cv, (if fn.retTy.isVoid = true then cv = .void else Sem.castVal m' fn.retTy ret = some cv) ∧ c.post prog.tags owned v m args cv m' v)
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c :=
  gz_to_contractSafe fspec hname hnonvar hproto hptys hsimple
    (fun v owned m os args hInv hcp hawt _ => let ⟨file, rest, hargs, hrdy, hex⟩ := hpre v owned m args hcp hawt; hargs ▸ hInv.toGzFilePre hrdy hex)
    (fun v owned m os args ret m' os' hInv hcp hawt _ _ ⟨hrok, hstr, hdisj⟩ => by
      obtain ⟨cv, hcv, hcp'⟩ := hret v owned m m' args ret hcp hrok
      rcases hdisj with heff | ⟨gb, cm, freed, hhd, heff, hall⟩
      · exact ⟨cv, hcv, [], fun _ => False, fun _ => False, fun _ => False, owned, v, heff,
          fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim),
          fun _ hf => False.elim hf, fun _ h => Or.inl h, hcp', hInv.os_ro heff hstr⟩
      · obtain ⟨file, rest, hargs, hrdy, _⟩ := hpre v owned m args hcp hawt; rw [hargs] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        rcases hrdy with hc | ⟨_, ⟨gb', hpb, hhas⟩⟩; cases hc; injection hpb with hgb; subst hgb
        obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hgw_inv, hgw_own, _⟩ := hInv.lookup_gz hhas
        let gw' : GzWitness := if cm then { gw with msg? := none } else gw
        have hupd : ∀ gw0, gw0.gzBid = gb → GzStateInv prog.tags gEnv m gw0 → gw'.gzBid = gw0.gzBid ∧ (∀ b ∈ gw'.ownedList, b ∈ gw0.ownedList) ∧ GzStateInv prog.tags gEnv m' gw' ∧ (∀ b, freed b → b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) := by
          intro gw0 hbid0 hinv0; cases gzWitness_eq_of_inv (hbid.trans hbid0.symm) hgw_inv hinv0
          obtain ⟨hi', hfr, _⟩ := hall gw hbid hgw_inv
          exact ⟨by cases cm <;> rfl, fun b hb => by cases cm; exact hb; exact gw_clear_msg_owned_sub hb, hi', hfr⟩
        obtain ⟨owned', _, hownf, hInv'⟩ := hInv.update_gz hhas gw' hupd heff hstr (hall gw hbid hgw_inv).2.2.1 (hall gw hbid hgw_inv).2.2.2
        exact ⟨cv, hcv, [], fun b => b = gb, fun _ => False, freed, owned', v, heff,
          fun b _ hmut => hmut.elim (fun ht => False.elim (touchesBlock_nil _ ht)) fun h2 => h2.elim (fun heq => Or.inl (heq ▸ hgw_own gb (hbid ▸ by simp [GzWitness.ownedList]))) (fun hfr => Or.inl (hgw_own b ((hall gw hbid hgw_inv).2.1 b hfr).1)),
          fun _ hf => False.elim hf, hownf, hcp', hInv'⟩)
    hnotMulti

theorem gzOff64Wrap_ret_vc {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {m : Mem} {os : OSState} {r : RegEnv} {k : ContPost} {rv : BitVec 64}
    (hr : r.lookup "ret" = some (.int .i64 rv, .typedef "z_off64_t" (.int .i64))) (hk : k.onReturn (.int .i64 rv) m os) :
    vcStmtListGen true prog cfg contracts baseEnv (.typedef "z_off_t" (.int .i64)) k { regs := r, stack := [], mem := m, os := os }
      [.returnStmt (some (.cond (.binary .eq (.var "ret") (.cast (.typedef "z_off_t" (.int .i64)) (.var "ret"))) (.cast (.typedef "z_off_t" (.int .i64)) (.var "ret")) (.unary .neg (.lit 1))))] := by
  have hfs : m.freeStack [] = m := by cases m; simp [Mem.freeStack]
  rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only; rw [hr]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcExprR; unfold vcExprR; dsimp only; rw [hr]; refine ⟨rfl, by decide, Val.noConfusion, vcCast_i64 rfl (vcBinary_i64_cmp (Or.inl rfl) rfl rfl ?_)⟩
  simp only [Sem.cmpOrd, beq_self_eq_true]; apply vcBranch_int_ne_zero (by decide)
  unfold vcExprR; unfold vcExprR; dsimp only; rw [hr]; refine ⟨rfl, by decide, Val.noConfusion, vcCast_i64 rfl (vcReturn_i64 rfl ?_)⟩
  dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact hk

/-! ## `gz_open` Shared State & Tail Lemmas -/

abbrev gzOpenRegs (excl ofl : BitVec 32) (lenV : Val) (gzBid modeB pathB : BlockId) (curOff pathOff : Int64) (fd : BitVec 32) : RegEnv :=
  [("exclusive", .int .i32 excl, .int .i32), ("oflag", .int .i32 ofl, .int .i32), ("len", lenV, .typedef "z_size_t" (.int .u64)),
   ("state", .ptr gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("mode", .ptr modeB curOff, .ptr (.const_ (.int .i8))),
   ("fd", .int .i32 fd, .int .i32), ("path", .ptr pathB pathOff, .ptr (.const_ .void))]

abbrev gzOpenVals (modeV lvl strat dir : BitVec 32) : FieldVals :=
  FieldVals.set (FieldVals.set (FieldVals.set (FieldVals.set (FieldVals.set (FieldVals.set (FieldVals.set (FieldVals.set FieldVals.empty
    "size" (.int .u32 0)) "want" (.int .u32 8192)) "err" (.int .i32 0)) "msg" .null)
    "mode" (.int .i32 modeV)) "level" (.int .i32 lvl)) "strategy" (.int .i32 strat)) "direct" (.int .i32 dir)

def gzOpenMeas (s : SymState) : Nat :=
  match s.regs.lookup "mode" with | some (.ptr b off, _) => (s.mem.strlenAt b off).getD 0 | _ => 0

def gzOpenLoopInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  s.stack = [] ∧ s.os = s0.os ∧
  ∃ (gzBid pathB modeB : BlockId) (pathOff curOff : Int64) (fd ofl excl modeV lvl strat dir : BitVec 32) (curLen : Nat) (gzBlk : Block),
    s0.regs.lookup "state" = some (.ptr gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)) ∧
    s0.regs.lookup "path" = some (.ptr pathB pathOff, .ptr (.const_ .void)) ∧
    s0.regs.lookup "fd" = some (.int .i32 fd, .int .i32) ∧ (∃ mo0, s0.regs.lookup "mode" = some (.ptr modeB mo0, .ptr (.const_ (.int .i8)))) ∧
    s.regs = gzOpenRegs excl ofl .undef gzBid modeB pathB curOff pathOff fd ∧
    s.mem.blocks gzBid = some gzBlk ∧ gzBlk.kind = .heap ∧ gzBlk.perm = .rw ∧ 248 ≤ gzBlk.size ∧ 8 ≤ gzBlk.align ∧
    s.mem.strlenAt modeB curOff = some curLen ∧ curLen = n ∧
    (modeV.toInt = 0 ∨ modeV.toInt = 7247 ∨ modeV.toInt = 31153 ∨ modeV.toInt = 1) ∧ (-1 ≤ dir.toInt ∧ dir.toInt ≤ 1) ∧
    StructAt prog.tags s.mem gzBid 0 gzStateSchema true (gzOpenVals modeV lvl strat dir) ∧
    OSLocalEffect s0.mem s.mem s0.os s.os [] (fun b => b = gzBid) (fun _ => False) (fun _ => False) ∧ LibGlobalsOk prog gEnv m0 os0 s.mem s.os

def gzOpenAnnCfg (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnConfig where
  stkVars := []
  loops := fun i => if i == 0 then some ⟨gzOpenLoopInv prog gEnv m0 os0, gzOpenMeas⟩ else none

noncomputable def gzOpenSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (gzlibLibcSpecEnv h userExt) (gz_resetCoreSpec h userExt).spec

theorem gzOpenSpecs_lookup_reset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (gzOpenSpecs h userExt).toContracts "gz_reset" = some (gz_resetCoreSpec h userExt).spec.toCallContract := by
  have h1 : gzOpenSpecs h userExt "gz_reset" = some (gz_resetCoreSpec h userExt).spec := (gz_resetCoreSpec h userExt).insert_lookup _
  simp [SpecEnv.toContracts, h1]

theorem gzOpenSpecs_lookup_libc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {sym : String} (hne : sym ≠ "gz_reset") :
    (gzOpenSpecs h userExt).toContracts sym = (gzlibLibcSpecEnv h userExt).toContracts sym := by
  have hsym := (gz_resetCoreSpec h userExt).sym_eq; have h1 : gzOpenSpecs h userExt sym = gzlibLibcSpecEnv h userExt sym := by unfold gzOpenSpecs; exact SpecEnv.insert_ne _ _ (by rw [hsym]; exact hne)
  simp [SpecEnv.toContracts, h1]

theorem gz_open_null_post {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState} {args : List Val}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (heff : OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False))
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk) (hbud : os'.readBudget = os.readBudget) :
    FrozenGzOpenPost prog gEnv m0 os0 m os args .null m' os' := by
  have hlib' := OSLocalEffect.to_libGlobalsOk hlib heff (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => hstr_eq⟩) (fun _ => hstr_eq)
  have hfp := OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨touchesBlock_nil b, id, id, hna, fun _ => hstr_eq⟩) (fun _ _ _ hf => False.elim hf)
  have hstk := OSLocalEffect.to_stackPostPreserved_lib hlib heff hstr_eq (fun b _ _ _ => ⟨touchesBlock_nil b, id⟩)
  exact ⟨⟨hlib', heff.2.1, hstr_eq, hstk, hbud, Or.inl ⟨rfl, hfp, OSLocalEffect.to_noHeapLeak heff (fun _ hf => hf)⟩⟩,
    fun _ => False, heff, fun _ _ hf => hf, fun _ h _ => by cases h⟩

private theorem gz_open_strLit_fmt_ok {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid) (base : UInt64) :
    Libc.printfFmtOk (allocAt m bid hle ("%s".utf8ByteSize + 1) 1 .ro .global base (fun i => .byte (("%s".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)) bid 0 :=
  allocAt_strLit_printfFmtOk hle base "%s" (by decide) (by decide) (by decide)

theorem gz_open_vals_set {m : Mem} {tags : TypeEnv} {b : BlockId} {modeV lvl strat dir : BitVec 32} :
    (∀ v, StructAt tags m b 0 gzStateSchema true (FieldVals.set (gzOpenVals modeV lvl strat dir) "mode" (.int .i32 v)) → StructAt tags m b 0 gzStateSchema true (gzOpenVals v lvl strat dir)) ∧
    (∀ v, StructAt tags m b 0 gzStateSchema true (FieldVals.set (gzOpenVals modeV lvl strat dir) "level" (.int .i32 v)) → StructAt tags m b 0 gzStateSchema true (gzOpenVals modeV v strat dir)) ∧
    (∀ v, StructAt tags m b 0 gzStateSchema true (FieldVals.set (gzOpenVals modeV lvl strat dir) "strategy" (.int .i32 v)) → StructAt tags m b 0 gzStateSchema true (gzOpenVals modeV lvl v dir)) ∧
    (∀ v, StructAt tags m b 0 gzStateSchema true (FieldVals.set (gzOpenVals modeV lvl strat dir) "direct" (.int .i32 v)) → StructAt tags m b 0 gzStateSchema true (gzOpenVals modeV lvl strat v)) :=
  ⟨fun _ h => h.sub_vals (by dsimp only [gzOpenVals]; gz_sub_vals_tac),
   fun _ h => h.sub_vals (by dsimp only [gzOpenVals]; gz_sub_vals_tac),
   fun _ h => h.sub_vals (by dsimp only [gzOpenVals]; gz_sub_vals_tac),
   fun _ h => h.sub_vals (by dsimp only [gzOpenVals]; gz_sub_vals_tac)⟩

private theorem gz_open_vals_path_fd_set_mode {m : Mem} {tags : TypeEnv} {b : BlockId}
    {modeV modeV' lvl strat dir : BitVec 32} {pathBid : BlockId} {fd' : BitVec 32}
    (hs : StructAt tags m b 0 gzStateSchema true
      (FieldVals.set (FieldVals.set (FieldVals.set (gzOpenVals modeV lvl strat dir) "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) "mode" (.int .i32 modeV'))) :
    StructAt tags m b 0 gzStateSchema true
      (FieldVals.set (FieldVals.set (gzOpenVals modeV' lvl strat dir) "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) :=
  hs.sub_vals (by dsimp only [gzOpenVals]; gz_sub_vals_tac)

private theorem gz_open_vals_path_fd_drop_start {m : Mem} {tags : TypeEnv} {b : BlockId}
    {modeF lvl strat dir : BitVec 32} {pathBid : BlockId} {fd' : BitVec 32} {stV : Val}
    (hs : StructAt tags m b 0 gzStateSchema true
      (FieldVals.set (FieldVals.set (FieldVals.set (gzOpenVals modeF lvl strat dir) "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) "start" stV)) :
    StructAt tags m b 0 gzStateSchema true
      (FieldVals.set (FieldVals.set (gzOpenVals modeF lvl strat dir) "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) :=
  hs.sub_vals (by dsimp only [gzOpenVals]; gz_sub_vals_tac)

private theorem gz_open_vals_path_fd_drop_start2 {m : Mem} {tags : TypeEnv} {b : BlockId}
    {modeF lvl strat dir : BitVec 32} {pathBid : BlockId} {fd' : BitVec 32} {stV1 stV2 : Val}
    (hs : StructAt tags m b 0 gzStateSchema true
      (FieldVals.set (FieldVals.set (FieldVals.set (FieldVals.set (gzOpenVals modeF lvl strat dir) "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) "start" stV1) "start" stV2)) :
    StructAt tags m b 0 gzStateSchema true
      (FieldVals.set (FieldVals.set (gzOpenVals modeF lvl strat dir) "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) :=
  hs.sub_vals (by dsimp only [gzOpenVals]; gz_sub_vals_tac)

private def gzOpenTail5 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match annotateCStmt (gzOpenAnnCfg prog gEnv m0 os0) gzlibTU_fn_gz_open.body with
  | .block ss => ss.drop 24
  | _ => []

private def gzOpenTail11 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match annotateCStmt (gzOpenAnnCfg prog gEnv m0 os0) gzlibTU_fn_gz_open.body with
  | .block ss => ss.drop 18
  | _ => []

def gzOpenDirInv (prog : Prog) (m : Mem) (os : OSState) (gzBid modeB pathB : BlockId)
    (curOff pathOff : Int64) (fdVal excl ofl modeV lvl strat : BitVec 32) (sD : SymState) : Prop :=
  sD.stack = [] ∧ sD.os = os ∧
  ∃ (dir' : BitVec 32) (gzBlkD : Block), sD.regs = gzOpenRegs excl ofl .undef gzBid modeB pathB curOff pathOff fdVal ∧
    sD.mem.blocks gzBid = some gzBlkD ∧ gzBlkD.kind = .heap ∧ gzBlkD.perm = .rw ∧ 248 ≤ gzBlkD.size ∧ 8 ≤ gzBlkD.align ∧
    (modeV.toInt = 7247 → -1 ≤ dir'.toInt ∧ dir'.toInt ≤ 1) ∧ (modeV.toInt ≠ 7247 → dir'.toInt = 0 ∨ dir'.toInt = 1) ∧
    StructAt prog.tags sD.mem gzBid 0 gzStateSchema true (gzOpenVals modeV lvl strat dir') ∧
    OSLocalEffect m sD.mem os os [] (fun _ => False) (fun b => b = gzBid) (fun _ => False)

private def gzOpenFdInv (prog : Prog) (m : Mem) (os : OSState) (gzBid pathBid modeB pathB : BlockId)
    (curOff pathOff : Int64) (lenBv : BitVec 64) (plen' : Nat) (fdVal excl ofl2 modeV lvl strat dir' : BitVec 32) (sF : SymState) : Prop :=
  sF.stack = [] ∧ sF.os = os ∧
  ∃ (fd' : BitVec 32) (gzBlkF pBlkF : Block), sF.regs = gzOpenRegs excl ofl2 (.int .u64 lenBv) gzBid modeB pathB curOff pathOff fdVal ∧
    sF.mem.blocks gzBid = some gzBlkF ∧ gzBlkF.kind = .heap ∧ gzBlkF.perm = .rw ∧ 248 ≤ gzBlkF.size ∧ 8 ≤ gzBlkF.align ∧
    sF.mem.blocks pathBid = some pBlkF ∧ pBlkF.kind = .heap ∧ pBlkF.perm = .rw ∧ sF.mem.strlenAt pathBid 0 = some plen' ∧
    StructAt prog.tags sF.mem gzBid 0 gzStateSchema true (FieldVals.set (FieldVals.set (gzOpenVals modeV lvl strat dir') "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) ∧
    OSLocalEffect m sF.mem os os [] (fun _ => False) (fun b => b = gzBid ∨ b = pathBid) (fun _ => False)

theorem gz_open_free_gz_ret_null {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {gzBid pathB modeB : BlockId} {pathOff modeOff : Int64} {fdVal : BitVec 32}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hgz_none_m : m.blocks gzBid = none)
    (rCur : RegEnv) (mCur : Mem) (gzBlkCur : Block) (kCur : ContPost)
    (hst_lu : rCur.lookup "state" = some (.ptr gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hkret : kCur.onReturn = (fnEntryPost gzlibTU_fn_gz_open (FrozenGzOpenPost prog gEnv m0 os0) m os [.ptr pathB pathOff, .int .i32 fdVal, .ptr modeB modeOff]).onReturn)
    (hgb : mCur.blocks gzBid = some gzBlkCur) (hgk : gzBlkCur.kind = .heap)
    (heffCur : OSLocalEffect m mCur os os [] (fun _ => False) (fun b => b = gzBid) (fun _ => False))
    (hfr_lu : rCur.lookup "free" = none := by rfl) :
    vcStmtListGen true prog zlibPointerConfig (gzOpenSpecs h userExt).toContracts prog.globalEnv (.typedef "gzFile" (.ptr (.structTy "gzFile_s"))) kCur
      { regs := rCur, stack := [], mem := mCur, os := os } [.expr (.call (.var "free") [.var "state"]), .returnStmt (some (.lit 0 .i32 .none .dec none))] := by
  have hfs_id : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; rw [hfr_lu]; dsimp only [List.lookup, CTy.unqual]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_free ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; unfold vcExprR; rw [hst_lu]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs; dsimp only [List.nil_append, CallSpec.toCallContract, freeSpec, CallSpec.of_ext, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, List.length, List.drop, List.map, bind, Option.bind, pure, Pure.pure, ↓reduceIte]
  refine ⟨Or.inr ⟨gzBid, rfl, gzBlkCur, hgb, hgk⟩, ?_⟩; rintro _ mFr osFr ⟨rfl, rfl, hleFr, _, hfr⟩
  obtain ⟨hnoneFr, hothFr⟩ := hfr gzBid rfl
  have heffFr : OSLocalEffect m mFr osFr osFr [] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_free_fresh heffCur hgz_none_m (OSLocalEffect.of_free_heap hleFr hgb hgk hnoneFr hothFr) (fun _ ⟨h1, h2⟩ => h2 h1)
  rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; rw [hkret]; refine vcReturn_zero_ptr rfl ?_
  dsimp only [fnEntryPost, SymState.exitFn, List.map]; rw [hfs_id]; exact gz_open_null_post hlib heffFr rfl rfl

private theorem gz_open_tail5_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {gzBid pathBid modeB pathB : BlockId} {curOff pathOff modeOff : Int64} {lenBv : BitVec 64} {plen' : Nat}
    {fdVal excl ofl2 modeV lvl strat dir' : BitVec 32} {k : ContPost}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hgz_none_m : m.blocks gzBid = none) (hp_none_m : m.blocks pathBid = none)
    (hp_ne_gz : pathBid ≠ gzBid) (hgz_ne_err : gzBid ≠ os.errnoBlk) (hp_ne_err : pathBid ≠ os.errnoBlk)
    (hmode_nz : modeV.toInt = 7247 ∨ modeV.toInt = 31153 ∨ modeV.toInt = 1)
    (hdir_r : modeV.toInt = 7247 → -1 ≤ dir'.toInt ∧ dir'.toInt ≤ 1)
    (hdir_w : modeV.toInt ≠ 7247 → dir'.toInt = 0 ∨ dir'.toInt = 1)
    (hk : k.onReturn = (fnEntryPost gzlibTU_fn_gz_open (FrozenGzOpenPost prog gEnv m0 os0) m os [.ptr pathB pathOff, .int .i32 fdVal, .ptr modeB modeOff]).onReturn)
    (sF : SymState) (hJF : gzOpenFdInv prog m os gzBid pathBid modeB pathB curOff pathOff lenBv plen' fdVal excl ofl2 modeV lvl strat dir' sF) :
    vcStmtListGen true prog zlibPointerConfig (gzOpenSpecs h userExt).toContracts prog.globalEnv
      (.typedef "gzFile" (.ptr (.structTy "gzFile_s"))) k sF (gzOpenTail5 prog gEnv m0 os0) := by
  dsimp only [gzOpenTail5, gzOpenAnnCfg, gzlibTU_fn_gz_open, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux, List.drop]
  have hfs_id : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hlib_eff : ∀ {m' : Mem} {a : BlockId → Prop}, OSLocalEffect m m' os os [] (fun _ => False) a (fun _ => False) → LibGlobalsOk prog gEnv m0 os0 m' os :=
    fun he => OSLocalEffect.to_libGlobalsOk hlib he (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => rfl⟩) (fun _ => rfl)
  have hgz_fresh_m0 := LibGlobalsOk.fresh_not_m0 hlib hgz_none_m
  have hp_fresh_m0 := LibGlobalsOk.fresh_not_m0 hlib hp_none_m
  rcases sF with ⟨rF, stkF, mF, osF⟩
  rcases hJF with ⟨hstkF, hosF, fd', gzBlkF, pBlkF, hregsF, hgbF, hgkF, hgpF, hgsF, hgaF, hpF, hpkF, hppF, hplF, hsatF, heffF⟩
  dsimp only at hstkF hosF hregsF hgbF hpF hplF hsatF heffF; subst stkF; subst osF; subst rF
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk]; gz_read h, hsatF, "fd"; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_eq ?_)
  by_cases hfd'_m1 : fd' = BitVec.ofInt 32 (-1)
  · rw [hfd'_m1]; apply vcBranch_int_ne_zero (by decide); unfold vcStmtGen; rw [vcStmtListGen_cons_mk]
    unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_free ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; gz_read h, hsatF, "path"; unfold vcCallArgs
    dsimp only [List.nil_append, CallSpec.toCallContract, freeSpec, CallSpec.of_ext, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, List.length, List.drop, List.map, bind, Option.bind, pure, Pure.pure, ↓reduceIte]
    refine ⟨Or.inr ⟨pathBid, rfl, pBlkF, hpF, hpkF⟩, ?_⟩; rintro _ mFr1 osFr1 ⟨rfl, rfl, hleFr1, _, hfr1⟩
    obtain ⟨hnoneFr1, hothFr1⟩ := hfr1 pathBid rfl
    have heffFr1 : OSLocalEffect m mFr1 osFr1 osFr1 [] (fun _ => False) (fun b => b = gzBid) (fun _ => False) :=
      OSLocalEffect.step_free_fresh heffF hp_none_m (OSLocalEffect.of_free_heap hleFr1 hpF hpkF hnoneFr1 hothFr1) (fun _ ⟨hb, hne⟩ => hb.elim id fun hp => False.elim (hne hp))
    exact gz_open_free_gz_ret_null h userExt hlib hgz_none_m _ mFr1 gzBlkF _ rfl hk ((hothFr1 gzBid hp_ne_gz.symm).trans hgbF) hgkF heffFr1
  · simp only [BitVec.toInt_inj, hfd'_m1, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
    let J_app : SymState → Prop := fun sP => sP.stack = [] ∧ sP.os = os ∧
      ∃ (modeF : BitVec 32) (gzBlkP pBlkP : Block), sP.regs = gzOpenRegs excl ofl2 (.int .u64 lenBv) gzBid modeB pathB curOff pathOff fdVal ∧
        (modeF.toInt = 7247 ∨ modeF.toInt = 31153) ∧ (modeF.toInt = 7247 → -1 ≤ dir'.toInt ∧ dir'.toInt ≤ 1) ∧ (modeF.toInt = 31153 → dir'.toInt = 0 ∨ dir'.toInt = 1) ∧
        sP.mem.blocks gzBid = some gzBlkP ∧ gzBlkP.kind = .heap ∧ gzBlkP.perm = .rw ∧ 248 ≤ gzBlkP.size ∧ 8 ≤ gzBlkP.align ∧
        sP.mem.blocks pathBid = some pBlkP ∧ pBlkP.kind = .heap ∧ pBlkP.perm = .rw ∧ sP.mem.strlenAt pathBid 0 = some plen' ∧
        StructAt prog.tags sP.mem gzBid 0 gzStateSchema true (FieldVals.set (FieldVals.set (gzOpenVals modeF lvl strat dir') "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) ∧
        OSLocalEffect m sP.mem os os [] (fun _ => False) (fun b => b = gzBid ∨ b = pathBid) (fun _ => False)
    refine vcStmtListGen_split1 J_app (by intro _; rfl) (by intro _; rfl) ?_ ?_
    · rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]; gz_read h, hsatF, "mode"; rw [vcExprR_lit_mk]; refine vcBinary_i32_eq ?_
      by_cases hma : modeV = BitVec.ofInt 32 1
      · rw [hma]; apply vcBranch_int_ne_zero (by decide); have hma_ne : modeV.toInt ≠ 7247 := by rw [hma]; decide
        unfold vcStmtGen; rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
        refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_LSEEK ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; gz_read h, hsatF, "fd"
        rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
        refine ⟨⟨LibGlobalsOk.validErrno (hlib_eff heffF), fd', 0, BitVec.ofInt 32 2, by gz_ext_args2⟩, ?_⟩; rintro _ mL1 osL1 ⟨hels1, _, _, rfl⟩
        have hosL1 := hels1.1; subst osL1; have heffL1 := OSLocalEffect.step_errnoOnly_valid heffF (LibGlobalsOk.validErrno (hlib_eff heffF)) hels1
        have hsatL1 := hsatF.of_blocks_eq (hels1.2.2.1 gzBid hgz_ne_err)
        rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; gz_write_discard h, hsatL1, "mode"; apply vcCast_i32; refine ⟨vst_int _, fun mL2 _ hsatL2 hmutL2 => ?_⟩
        obtain ⟨gzBlkL2, hgbL2, hmL2, _⟩ := hmutL2.2.2 gzBlkF ((hels1.2.2.1 gzBid hgz_ne_err).trans hgbF)
        dsimp only [IntKind.bits] at hsatL2
        (try dsimp only); rw [exitBlock_same_len]
        exact ⟨rfl, rfl, BitVec.ofInt 32 31153, gzBlkL2, pBlkF, rfl, Or.inr (by decide),
          fun hc => False.elim (by revert hc; decide), fun _ => hdir_w hma_ne,
          hgbL2, hmL2.2.2.2.1.trans hgkF, hmL2.2.2.1.trans hgpF, hmL2.1 ▸ hgsF, hmL2.2.1 ▸ hgaF, (hmutL2.2.1 pathBid hp_ne_gz).trans ((hels1.2.2.1 pathBid hp_ne_err).trans hpF), hpkF, hppF,
          by rwa [strlenAt_of_blocks_eq ((hmutL2.2.1 pathBid hp_ne_gz).trans (hels1.2.2.1 pathBid hp_ne_err))],
          gz_open_vals_path_fd_set_mode hsatL2,
          OSLocalEffect.step_fresh_block_mut heffL1 hgz_none_m (OSLocalEffect.of_memMutRange_block hmutL2 (Option.isSome_iff_exists.mpr ⟨_, (hels1.2.2.1 gzBid hgz_ne_err).trans hgbF⟩))⟩
      · simp only [BitVec.toInt_inj, hma, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
        have hmf_rw : modeV.toInt = 7247 ∨ modeV.toInt = 31153 := by rcases hmode_nz with h1 | h2 | h3; exact Or.inl h1; exact Or.inr h2; exact False.elim (hma (by apply BitVec.eq_of_toInt_eq; simpa using h3))
        exact ⟨rfl, rfl, modeV, gzBlkF, pBlkF, rfl, hmf_rw, hdir_r, fun hw => hdir_w (by omega), hgbF, hgkF, hgpF, hgsF, hgaF, hpF, hpkF, hppF, hplF, hsatF, heffF⟩
    · rintro ⟨rP, stkP, mP, osP⟩ ⟨hstkP, hosP, modeF, gzBlkP, pBlkP, hregsP, hmf_rw, hdir_r', hdir_w', hgbP, hgkP, hgpP, hgsP, hgaP, hpP, hpkP, hppP, hplP, hsatP, heffP⟩
      dsimp only at hstkP hosP hregsP hgbP hpP hplP hsatP heffP; subst stkP; subst osP; subst rP
      let J_st : SymState → Prop := fun sS => sS.stack = [] ∧ sS.os = os ∧
        ∃ (gzBlkS pBlkS : Block), sS.regs = gzOpenRegs excl ofl2 (.int .u64 lenBv) gzBid modeB pathB curOff pathOff fdVal ∧
          sS.mem.blocks gzBid = some gzBlkS ∧ gzBlkS.kind = .heap ∧ gzBlkS.perm = .rw ∧ 248 ≤ gzBlkS.size ∧ 8 ≤ gzBlkS.align ∧
          sS.mem.blocks pathBid = some pBlkS ∧ pBlkS.kind = .heap ∧ pBlkS.perm = .rw ∧ sS.mem.strlenAt pathBid 0 = some plen' ∧
          StructAt prog.tags sS.mem gzBid 0 gzStateSchema true (FieldVals.set (FieldVals.set (gzOpenVals modeF lvl strat dir') "path" (.ptr pathBid 0)) "fd" (.int .i32 fd')) ∧
          (modeF.toInt = 7247 → ∃ stVal : Int, readIntField? prog.tags sS.mem (.ptr gzBid 0) "gz_state" "start" = some stVal ∧ 0 ≤ stVal) ∧
          OSLocalEffect m sS.mem os os [] (fun _ => False) (fun b => b = gzBid ∨ b = pathBid) (fun _ => False)
      refine vcStmtListGen_split1 J_st (by intro _; rfl) (by intro _; rfl) ?_ ?_
      · rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]; gz_read h, hsatP, "mode"; rw [vcExprR_lit_mk]; refine vcBinary_i32_eq ?_
        by_cases hmrP : modeF = BitVec.ofInt 32 7247
        · rw [hmrP]; apply vcBranch_int_ne_zero (by decide)
          unfold vcStmtGen; rw [vcStmtListGen_cons_mk]; unfold vcStmtGen
          refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "start" = some _) (by decide) ?_
          unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_LSEEK ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; gz_read h, hsatP, "fd"
          rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
          refine ⟨⟨LibGlobalsOk.validErrno (hlib_eff heffP), fd', 0, BitVec.ofInt 32 1, by gz_ext_args2⟩, ?_⟩; rintro _ mS1 osS1 ⟨hels2, stRet, hst_ge_m1, rfl⟩
          have hosS1 := hels2.1; subst osS1; have heffS1 := OSLocalEffect.step_errnoOnly_valid heffP (LibGlobalsOk.validErrno (hlib_eff heffP)) hels2
          have hsatS1 := hsatP.of_blocks_eq (hels2.2.2.1 gzBid hgz_ne_err)
          gz_write_direct hsatS1, "start"; apply vcCast_i64 rfl; refine ⟨vst_int _, fun mS2 _ hsatS2 hmutS2 => ?_⟩
          have heffS2 := OSLocalEffect.step_fresh_block_mut heffS1 hgz_none_m (OSLocalEffect.of_memMutRange_block hmutS2 (Option.isSome_iff_exists.mpr ⟨_, (hels2.2.2.1 gzBid hgz_ne_err).trans hgbP⟩))
          obtain ⟨gzBlkS2, hgbS2, hmS2, _⟩ := hmutS2.2.2 gzBlkP ((hels2.2.2.1 gzBid hgz_ne_err).trans hgbP)
          have hpS2 : mS2.blocks pathBid = some pBlkP := (hmutS2.2.1 pathBid hp_ne_gz).trans ((hels2.2.2.1 pathBid hp_ne_err).trans hpP)
          have hplS2 : mS2.strlenAt pathBid 0 = some plen' := by rwa [strlenAt_of_blocks_eq ((hmutS2.2.1 pathBid hp_ne_gz).trans (hels2.2.2.1 pathBid hp_ne_err))]
          rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]; gz_read h, hsatS2, "start"
          refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcBinary_i64_i32_cmp (Or.inl rfl) rfl rfl ?_)
          have hst_toInt : (BitVec.ofInt 64 stRet.toInt).toInt = stRet.toInt := by change (BitVec.ofInt 64 stRet.toBitVec.toInt).toInt = stRet.toBitVec.toInt; simp
          rw [hst_toInt, show (BitVec.ofInt 32 (-1)).toInt = -1 by decide]; simp only [Sem.cmpOrd]
          by_cases hst_m1 : stRet.toInt = -1
          · simp only [hst_m1, beq_self_eq_true]; apply vcBranch_int_ne_zero (by decide)
            gz_steps h; gz_write_discard h, hsatS2, "start"; apply vcCast_i32_to_i64; refine ⟨vst_int _, fun mS3 _ hsatS3 hmutS3 => ?_⟩
            obtain ⟨gzBlkS3, hgbS3, hmS3, _⟩ := hmutS3.2.2 gzBlkS2 hgbS2
            dsimp only at hsatS3
            (try dsimp only); rw [exitBlock_same_len]
            exact ⟨rfl, rfl, gzBlkS3, pBlkP, rfl, hgbS3, hmS3.2.2.2.1.trans (hmS2.2.2.2.1.trans hgkP), hmS3.2.2.1.trans (hmS2.2.2.1.trans hgpP), hmS3.1 ▸ hmS2.1 ▸ hgsP, hmS3.2.1 ▸ hmS2.2.1 ▸ hgaP,
              (hmutS3.2.1 pathBid hp_ne_gz).trans hpS2, hpkP, hppP, by rwa [strlenAt_of_blocks_eq (hmutS3.2.1 pathBid hp_ne_gz)],
              gz_open_vals_path_fd_drop_start2 hsatS3,
              fun _ => ⟨0, hsatS3.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide), Int.le_refl 0⟩,
              OSLocalEffect.step_fresh_block_mut heffS2 hgz_none_m (OSLocalEffect.of_memMutRange_block hmutS3 (Option.isSome_iff_exists.mpr ⟨_, hgbS2⟩))⟩
          · simp only [beq_false_of_ne hst_m1, Bool.false_eq_true]; apply vcBranch_int_eq_zero rfl
            dsimp only at hsatS2
            (try dsimp only); rw [exitBlock_same_len]
            exact ⟨rfl, rfl, gzBlkS2, pBlkP, rfl, hgbS2, hmS2.2.2.2.1.trans hgkP, hmS2.2.2.1.trans hgpP, hmS2.1 ▸ hgsP, hmS2.2.1 ▸ hgaP, hpS2, hpkP, hppP, hplS2,
              gz_open_vals_path_fd_drop_start hsatS2,
              fun _ => ⟨stRet.toInt, hsatS2.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) hst_toInt, by omega⟩, heffS2⟩
        · simp only [BitVec.toInt_inj, hmrP, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
          have hmrP_ne : modeF.toInt ≠ 7247 := fun heq => hmrP (by apply BitVec.eq_of_toInt_eq; simpa using heq)
          exact ⟨rfl, rfl, gzBlkP, pBlkP, rfl, hgbP, hgkP, hgpP, hgsP, hgaP, hpP, hpkP, hppP, hplP, hsatP, fun heq => False.elim (hmrP_ne heq), heffP⟩
      · rintro ⟨rS, stkS, mS, osS⟩ ⟨hstkS, hosS, gzBlkS, pBlkS, hregsS, hgbS, hgkS, hgpS, hgsS, hgaS, hpS, hpkS, hppS, hplS, hsatS, hst_ok, heffS⟩
        dsimp only at hstkS hosS hregsS hgbS hpS hplS hsatS hst_ok heffS; subst stkS; subst osS; subst rS
        let gw : GzWitness := ⟨gzBid, pathBid, none, none, none, none⟩
        have hgw_own_iff : ∀ b, b ∈ gw.ownedList ↔ b = gzBid ∨ b = pathBid := fun b => by simp [gw, GzWitness.ownedList, GzWitness.streamOwnedList]
        have hgw_nd : gw.ownedList.Nodup := by simp only [gw, GzWitness.ownedList, GzWitness.streamOwnedList, Option.toList_none, List.append_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]; exact hp_ne_gz.symm
        have hgw_fresh_m0 : HeapBlocksFreshFromLib m0 os0 gw.ownedList := fun b hb => (hgw_own_iff b).mp hb |>.elim (fun r => r ▸ hgz_fresh_m0) (fun r => r ▸ hp_fresh_m0)
        rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
        refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_reset ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_reset h userExt]
        refine ⟨(gz_resetCoreSpec h userExt).sym_eq, (gz_resetCoreSpec h userExt).retTy_eq.symm, by rw [(gz_resetCoreSpec h userExt).paramTys_eq], (gz_resetCoreSpec h userExt).variadic_eq.symm, ?_⟩
        rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
        refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; rw [vcCallArgs_nil_mk]; dsimp only [HAppend.hAppend, Append.append, List.append, List.reverse, List.reverseAux, CTy.decay]
        rw [coerceCallArgs_gz_reset h userExt gzBid, (gz_resetCoreSpec h userExt).pre_eq, (gz_resetCoreSpec h userExt).post_eq]
        refine ⟨⟨hlib_eff heffS, .ptr gzBid 0, gw, rfl, rfl, ⟨gzBlkS, hgbS, hgkS, hgpS, hgsS, hgaS⟩, hgw_nd, hgw_fresh_m0,
          ⟨modeF.toInt, 0, 8192, fd'.toInt, dir'.toInt, lvl.toInt, strat.toInt,
            hsatS.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl, hsatS.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide),
            hsatS.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide), hsatS.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl,
            hsatS.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl, hsatS.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl,
            hsatS.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl, hmf_rw, by decide, by decide, Or.inl rfl, hdir_r', hdir_w', hst_ok⟩,
          hsatS.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac), ⟨pBlkS, hpS, hpkS, hppS, plen', hplS⟩,
          ⟨0, hsatS.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide), Or.inl (hsatS.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac))⟩,
          fun _ => ⟨rfl, rfl, rfl⟩, fun sz hsz hpos => by have hsz0 : readNatField? prog.tags mS (.ptr gzBid 0) "gz_state" "size" = some 0 := hsatS.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide); rw [hsz0] at hsz; cases hsz; omega⟩, ?_⟩
        rintro _ mFin osFin ⟨⟨⟨_, hlibFin, herrFin, hstrFin, _, hbudFin, _⟩, _⟩, hresetAll⟩
        obtain ⟨hgzInvFin, heffR, _, _, _, _⟩ := hresetAll gw rfl (hsatS.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac))
          (Or.inl (hsatS.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac))) (fun _ => ⟨rfl, rfl, rfl⟩)
          (fun sz hsz hpos => by have hsz0 : readNatField? prog.tags mS (.ptr gzBid 0) "gz_state" "size" = some 0 := hsatS.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide); rw [hsz0] at hsz; cases hsz; omega)
        have heffFin : OSLocalEffect m mFin os osFin [] (fun _ => False) (fun b => b = gzBid ∨ b = pathBid) (fun _ => False) :=
          OSLocalEffect.step_fresh_block_mut heffS hgz_none_m (heffR.congr_freed fun _ => by simp [gw])
        rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ↓reduceIte]
        refine ⟨rfl, by decide, Val.noConfusion, vcCast_ptr_ptr (vcReturn_ptr_ptr ?_)⟩; dsimp only [SymState.exitFn, List.map]; rw [hk, hfs_id]
        have hstkFin := OSLocalEffect.to_stackPostPreserved_lib hlib heffFin hstrFin (fun b _ _ _ => ⟨touchesBlock_nil b, id⟩)
        refine ⟨⟨hlibFin, herrFin, hstrFin, hstkFin, hbudFin,
          Or.inr ⟨gw, rfl, rfl, rfl, rfl, rfl, fun b hb => (hgw_own_iff b).mp hb |>.elim (fun r => by subst r; simp [hgz_none_m]) (fun r => by subst r; simp [hp_none_m]),
            hgw_fresh_m0, hgzInvFin,
            OSLocalEffect.to_framePreserved heffFin (fun b _ hna => ⟨touchesBlock_nil b, id, id, fun he => hna (Or.inr he), fun _ => hstrFin⟩) (fun b _ hna ha => hna (Or.inl ((hgw_own_iff b).mpr ha))),
            OSLocalEffect.to_noHeapLeak heffFin (fun b ha => (hgw_own_iff b).mpr ha)⟩⟩,
          fun b => b = gzBid ∨ b = pathBid, heffFin, (fun hc => by cases hc), fun gw2 hret2 hinv2 b hb => ?_⟩
        injection hret2 with hbid2
        have hp_fin := hgzInvFin.2.2.1.choose_spec.2.2; have hp_fin2 := hinv2.2.2.1.choose_spec.2.2
        rw [← hbid2, hp_fin] at hp_fin2; injection hp_fin2 with hpe; injection hpe with hp2_eq
        dsimp only [gw] at hbid2 hp2_eq
        rcases hb with rfl | rfl
        · exact ⟨hbid2 ▸ by simp [GzWitness.ownedList], by simp [hgz_none_m], hgz_fresh_m0.1, hgz_fresh_m0.2⟩
        · exact ⟨hp2_eq ▸ by simp [GzWitness.ownedList], by simp [hp_none_m], hp_fresh_m0.1, hp_fresh_m0.2⟩

theorem gz_open_tail11_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {gzBid modeB pathB : BlockId} {curOff pathOff modeOff : Int64} {plen : Nat}
    {fdVal excl ofl modeV lvl strat : BitVec 32} {k : ContPost}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hgz_none_m : m.blocks gzBid = none)
    (hplen : m.strlenAt pathB pathOff = some plen)
    (hgz_ne_err : gzBid ≠ os.errnoBlk) (hpath_ne_err : pathB ≠ os.errnoBlk)
    (hmode_nz : modeV.toInt = 7247 ∨ modeV.toInt = 31153 ∨ modeV.toInt = 1)
    (hk : k.onReturn = (fnEntryPost gzlibTU_fn_gz_open (FrozenGzOpenPost prog gEnv m0 os0) m os [.ptr pathB pathOff, .int .i32 fdVal, .ptr modeB modeOff]).onReturn)
    (sD : SymState) (hJD : gzOpenDirInv prog m os gzBid modeB pathB curOff pathOff fdVal excl ofl modeV lvl strat sD) :
    vcStmtListGen true prog zlibPointerConfig (gzOpenSpecs h userExt).toContracts prog.globalEnv
      (.typedef "gzFile" (.ptr (.structTy "gzFile_s"))) k sD (gzOpenTail11 prog gEnv m0 os0) := by
  dsimp only [gzOpenTail11, gzOpenAnnCfg, gzlibTU_fn_gz_open, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux, List.drop]
  have hlib_eff : ∀ {m' : Mem} {a : BlockId → Prop}, OSLocalEffect m m' os os [] (fun _ => False) a (fun _ => False) → LibGlobalsOk prog gEnv m0 os0 m' os :=
    fun he => OSLocalEffect.to_libGlobalsOk hlib he (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => rfl⟩) (fun _ => rfl)
  obtain ⟨pathBlk0, hpathB_some, _, _, hplen_lt⟩ := strlenAt_spec hplen
  have hgz_ne_path : gzBid ≠ pathB := fun heq => by subst heq; rw [hgz_none_m] at hpathB_some; cases hpathB_some
  rcases sD with ⟨rD, stkD, mD, osD⟩
  rcases hJD with ⟨hstkD, hosD, dir', gzBlkD, hregsD, hgbD, hgkD, hgpD, hgsD, hgaD, hdir_r, hdir_w, hsatD, heffD⟩
  dsimp only at hstkD hosD hregsD hgbD hsatD heffD; subst stkD; subst osD; subst rD
  have hplenD : mD.strlenAt pathB pathOff = some plen := by
    rw [strlenAt_of_blocks_eq (OSLocalEffect.blocks_eq_of_isSome heffD (Option.isSome_iff_exists.mpr ⟨_, hpathB_some⟩) (fun ⟨_, hc, _⟩ => by cases hc) id id hpath_ne_err (fun _ => rfl))]; exact hplen
  -- 6. `len = strlen((const char *)path);`
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_strlen ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_cast_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; apply vcCast_ptr_ptr; rw [vcCallArgs_nil_mk]
  dsimp only [HAppend.hAppend, Append.append, List.append, List.reverse, List.reverseAux, CTy.decay, CallSpec.toCallContract, strlenSpec, CallSpec.of_ext, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, List.length, List.drop, List.map, bind, Option.bind, pure, Pure.pure, ↓reduceIte]
  refine ⟨⟨pathB, pathOff, plen, rfl, hplenD⟩, ?_⟩
  rintro rv_len m10 os10 ⟨hmu10, hos10, _, _, hargs10, _, hret10⟩; subst os10; cases hargs10; have := hret10 plen hplenD; subst this
  have heff10 := OSLocalEffect.step_roExt_same heffD (MemUnchanged.roExt hmu10); have hsat10 := hsatD.of_blocks_eq (hmu10.2 gzBid)
  have hgb10 : m10.blocks gzBid = some gzBlkD := (hmu10.2 gzBid).trans hgbD
  dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨by decide, rfl, rfl, ?_⟩
  apply vcCast_u64; refine ⟨vst_int _, vcBindVal_u64 fun lenBv hlenBv => ?_⟩
  dsimp only [gzOpenRegs, RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- 7. `state->path = (char *)malloc(len + 1);`
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "path" = some _) (by decide) ?_
  unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_malloc ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; rw [vcExprR_lit_mk]; refine vcBinary_u64_add_lit (by decide) ?_; rw [vcCallArgs_nil_mk]
  let needP : BitVec 64 := lenBv + BitVec.ofInt 64 1
  have hneedP_nat : needP.toNat = plen + 1 := by
    have hlim : ptrDiffLimit = 2 ^ 63 := rfl; have h1 : (BitVec.ofInt 64 1).toNat = 1 := by decide
    dsimp only [needP]; rw [hlenBv]; change (BitVec.ofNat 64 plen + BitVec.ofInt 64 1).toNat = plen + 1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨needP, by gz_ext_args2⟩, ?_⟩; rintro rv_m2 m11 os11 ⟨hos11, hle11, hres11⟩; subst os11
  rcases hres11 with ⟨rfl, hblks11⟩ | ⟨n_m2, pathBid, pBlk0, hargs_m2, rfl, _, hge11, hlt11, hp_none_10, hp_m11, hp_sz, _, hp_perm, hp_kind, _, hoth11⟩
  · have heff11 := OSLocalEffect.step_roExt_same heff10 (MemUnchanged.roExt ⟨hle11, hblks11⟩)
    have hsat11 := hsat10.of_blocks_eq (hblks11 gzBid)
    apply vcCast_ptr_null; gz_write_direct hsat11, "path"; apply vcCast_ptr_null; refine ⟨vst_null, fun m12 _ hsat12 hmut12 => ?_⟩
    obtain ⟨gzBlk12, hgb12, hm12, _⟩ := hmut12.2.2 gzBlkD ((hblks11 gzBid).trans hgb10)
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk]; gz_read h, hsat12, "path"; rw [vcExprR_lit_mk]; refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen; exact gz_open_free_gz_ret_null h userExt hlib hgz_none_m _ m12 gzBlk12 _ rfl hk hgb12 (hm12.2.2.2.1.trans hgkD)
      (OSLocalEffect.step_fresh_block_mut heff11 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut12 (Option.isSome_iff_exists.mpr ⟨_, (hblks11 gzBid).trans hgb10⟩)))
  · have hn2_eq : n_m2 = needP := by
      dsimp only [CallSpec.of_ext, List.length, List.drop, List.map, List.reverse, List.reverseAux, Sem.ofIntCast, IntKind.bits, ite_signed_u64] at hargs_m2
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hargs_m2
      exact (val_int_u64_inj (List.cons.inj hargs_m2).1).symm
    subst hn2_eq
    have hp_none_m : m.blocks pathBid = none := by
      cases hm_p : m.blocks pathBid with
      | none => rfl
      | some blk =>
        exfalso; have hne_p : pathBid ≠ os.errnoBlk := fun heq => by
          subst heq; obtain ⟨_, heb10, _⟩ := (hlib_eff heff10).2.2.errnoValid; rw [heff10.2.1, hp_none_10] at heb10; cases heb10
        have heq10 := OSLocalEffect.blocks_eq_of_isSome heff10 (Option.isSome_iff_exists.mpr ⟨_, hm_p⟩) (fun ⟨_, hc, _⟩ => by cases hc) id id hne_p (fun _ => rfl); rw [hp_none_10, hm_p] at heq10; cases heq10
    have hp_fresh_m0 := LibGlobalsOk.fresh_not_m0 hlib hp_none_m; have hp_ne_gz : pathBid ≠ gzBid := fun heq => by subst heq; rw [hp_none_10] at hgb10; cases hgb10
    have hp_ne_path : pathBid ≠ pathB := fun heq => by subst heq; rw [hp_none_m] at hpathB_some; cases hpathB_some
    have hp_ne_err : pathBid ≠ os.errnoBlk := hlib.2.2.errnoBlkEq ▸ hp_fresh_m0.2
    have heff11 : OSLocalEffect m m11 os os [] (fun _ => False) (fun b => b = gzBid ∨ b = pathBid) (fun _ => False) :=
      OSLocalEffect.step_malloc_ok heff10 hle11 hge11 hlt11 hp_none_10 hp_m11 hp_perm hp_kind hoth11
    have hsat11 := hsat10.of_blocks_eq (hoth11 gzBid hp_ne_gz.symm)
    apply vcCast_ptr_ptr; gz_write_direct hsat11, "path"; apply vcCast_ptr_ptr; refine ⟨vst_ptr _ _, fun m12 _ hsat12 hmut12 => ?_⟩
    have heff12 := OSLocalEffect.step_fresh_block_mut heff11 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut12 (Option.isSome_iff_exists.mpr ⟨_, (hoth11 gzBid hp_ne_gz.symm).trans hgb10⟩))
    obtain ⟨gzBlk12, hgb12, hm12, _⟩ := hmut12.2.2 gzBlkD ((hoth11 gzBid hp_ne_gz.symm).trans hgb10)
    have hp_m12 : m12.blocks pathBid = some pBlk0 := (hmut12.2.1 pathBid hp_ne_gz).trans hp_m11
    have hplen12 : m12.strlenAt pathB pathOff = some plen := by rwa [strlenAt_of_blocks_eq ((hmut12.2.1 pathB hgz_ne_path.symm).trans ((hoth11 pathB hp_ne_path.symm).trans (hmu10.2 pathB)))]
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk]; gz_read h, hsat12, "path"; rw [vcExprR_lit_mk]; refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    -- 8. `{ (void)snprintf(state->path, len + 1, "%s", (const char *)path); }`
    rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_snprintf ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [vcCallArgs_cons_mk]; gz_read h, hsat12, "path"
    rw [vcCallArgs_cons_mk, vcExprR_binary_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; rw [vcExprR_lit_mk]; refine vcBinary_u64_add_lit (by decide) ?_
    rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]
    refine ⟨by decide, fun fmtBid hle_fmt baseFmt => ?_⟩
    let m13 := allocAt m12 fmtBid hle_fmt ("%s".utf8ByteSize + 1) 1 .ro .global baseFmt (fun i => .byte (("%s".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)
    have hro13 := allocAt_strLit_roExt hle_fmt baseFmt "%s" (by decide); have heff13 := OSLocalEffect.step_roExt_same heff12 hro13
    have hsat13 := hsat12.of_roExt hro13; have hgb13 : m13.blocks gzBid = some gzBlk12 := (hro13.2.1 gzBid (lt_nextBlock_of_some hgb12)).trans hgb12
    have hp_m13 : m13.blocks pathBid = some pBlk0 := (hro13.2.1 pathBid (lt_nextBlock_of_some hp_m12)).trans hp_m12
    have hplen13 : m13.strlenAt pathB pathOff = some plen := by rwa [strlenAt_of_blocks_eq (hro13.2.1 pathB (lt_nextBlock_of_some (strlenAt_spec hplen12).choose_spec.1))]
    have hwr13 : Libc.validWritableRange m13 pathBid 0 needP.toNat = true := validWritableRange_iff.mpr ⟨pBlk0, hp_m13, hp_perm, inBounds_iff.mpr ⟨by decide, by change 0 + needP.toNat ≤ pBlk0.size; omega⟩⟩
    dsimp only; rw [vcCallArgs_cons_mk, vcExprR_cast_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; apply vcCast_ptr_ptr; rw [vcCallArgs_nil_mk]
    refine ⟨⟨LibGlobalsOk.validErrno (hlib_eff heff13), .ptr pathBid 0, needP, fmtBid, 0, [.ptr pathB pathOff],
      by gz_ext_args2,
      (fun hc => by cases hc), gz_open_strLit_fmt_ok hle_fmt baseFmt, Or.inr ⟨pathBid, 0, rfl, hwr13⟩⟩, ?_⟩
    rintro rv_sn m14 os14 ⟨hle14, hos14, buf_sn, sz_sn, fb_sn, fo_sn, va_sn, ret_sn, hargs_sn, rfl, hbody_sn⟩; subst os14
    have hargs_sn' : [Val.ptr pathBid 0, Val.int .u64 needP, Val.ptr fmtBid 0, Val.ptr pathB pathOff] = buf_sn :: Val.int .u64 sz_sn :: Val.ptr fb_sn fo_sn :: va_sn := by
      dsimp only [CallSpec.of_ext, List.length, List.drop, List.map, List.reverse, List.reverseAux, List.append, promoteVariadicArg_ptr, Sem.ofIntCast, IntKind.bits, ite_signed_u64] at hargs_sn
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hargs_sn
      exact hargs_sn
    have hbuf_sn := (List.cons.inj hargs_sn').1; have hsz_sn_eq : sz_sn = needP := (val_int_u64_inj (List.cons.inj (List.cons.inj hargs_sn').2).1).symm; subst hsz_sn_eq
    rcases hbody_sn with ⟨hzero, _⟩ | ⟨_, bb_sn, ob_sn, _, hbuf_eq, _, _, hoth14, herr14, _, hbb14⟩
    · omega
    · have hbuf_eq' := hbuf_sn.trans hbuf_eq; injection hbuf_eq' with hbb_eq hob_eq; subst hbb_eq hob_eq
      have heff14 := OSLocalEffect.step_fresh_block_mut heff13 hp_none_m (OSLocalEffect.of_snprintf_ok (bb := pathBid) (LibGlobalsOk.validErrno (hlib_eff heff13)) (Option.isSome_iff_exists.mpr ⟨pBlk0, hp_m13⟩) hp_ne_err hle14 hoth14 herr14 hbb14)
      have hsat14 := hsat13.of_blocks_eq (hoth14 gzBid hp_ne_gz.symm hgz_ne_err); have hgb14 : m14.blocks gzBid = some gzBlk12 := (hoth14 gzBid hp_ne_gz.symm hgz_ne_err).trans hgb13
      obtain ⟨pBlk14, hp_m14, hwa14, hslen14⟩ := hbb14 hp_ne_err pBlk0 hp_m13
      obtain ⟨plen', _, hplen'_str⟩ := hslen14 (inBounds_iff.mpr ⟨by decide, by change 0 + needP.toNat ≤ pBlk0.size; omega⟩)
      have hp_kind14 : pBlk14.kind = .heap := hwa14.metaEq.2.2.2.1.trans hp_kind; have hp_perm14 : pBlk14.perm = .rw := hwa14.metaEq.2.2.1.trans hp_perm
      have hplen14 : m14.strlenAt pathB pathOff = some plen := by rwa [strlenAt_of_blocks_eq (hoth14 pathB hp_ne_path.symm hpath_ne_err)]
      unfold vcCast; dsimp only [vcPureCast?, CTy.isVoid, CTy.unqual]; (try dsimp only); rw [exitBlock_same_len]
      -- 9. `oflag |= ...`
      let J_ofl : SymState → Prop := fun sO => ∃ ofl2 : BitVec 32, sO = { regs := gzOpenRegs excl ofl2 (.int .u64 lenBv) gzBid modeB pathB curOff pathOff fdVal, stack := [], mem := m14, os := os }
      refine vcStmtListGen_split1 J_ofl (by intro _; rfl) (by intro _; rfl) ?_ ?_
      · unfold vcStmtGen; unfold vcExprDiscard; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
        have hfin_ofl : ∀ rhsV : BitVec 32, ("oflag" ∉ ([] : List String) ∧ CTy.isConst (.int .i32) = false ∧
            match RegEnv.lookup (gzOpenRegs excl ofl (.int .u64 lenBv) gzBid modeB pathB curOff pathOff fdVal) "oflag" with
            | none => False | some (oldV, lty1) => lty1 = .int .i32 ∧ oldV ≠ .undef ∧
              vcBinary zlibPointerConfig prog.tags m14 .bitOr oldV (.int .i32) (.int .i32 rhsV) (.int .i32) fun rawV _ =>
                vcCast m14 (.int .i32) rawV fun cv _ => ValScalarTyped (.int .i32) cv ∧ vcBindVal cv fun nv =>
                  J_ofl { regs := RegEnv.set (gzOpenRegs excl ofl (.int .u64 lenBv) gzBid modeB pathB curOff pathOff fdVal) "oflag" nv (.int .i32), stack := [], mem := m14, os := os }) := fun rhsV =>
          ⟨by decide, rfl, rfl, Val.noConfusion, vcBinary_i32_bit (Or.inl rfl) (vcCast_i32 ⟨vst_int _, vcBindVal_i32 fun nv _ => ⟨nv, rfl⟩⟩)⟩
        unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only; gz_read h, hsat14, "mode"; rw [vcExprR_lit_mk]; refine vcBinary_i32_eq ?_
        by_cases hmr14 : modeV = BitVec.ofInt 32 7247
        · rw [hmr14]; apply vcBranch_int_ne_zero (by decide); unfold vcExprR; exact vcBinary_i32_bit (Or.inl rfl) (hfin_ofl _)
        · simp only [BitVec.toInt_inj, hmr14, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
          unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only; refine vcBinary_i32_bit (Or.inl rfl) ?_
          unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
          unfold vcBranch; dsimp only [vcTruthy]
          constructor <;>
          · intro _; unfold vcExprR; refine vcBinary_i32_bit (Or.inl rfl) ?_
            unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only; gz_read h, hsat14, "mode"; rw [vcExprR_lit_mk]; refine vcBinary_i32_eq ?_
            by_cases hmw14 : modeV = BitVec.ofInt 32 31153
            · rw [hmw14]; apply vcBranch_int_ne_zero (by decide); unfold vcExprR; exact vcBinary_i32_bit (Or.inl rfl) (vcBinary_i32_bit (Or.inl rfl) (hfin_ofl _))
            · simp only [BitVec.toInt_inj, hmw14, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl; unfold vcExprR; exact vcBinary_i32_bit (Or.inl rfl) (vcBinary_i32_bit (Or.inl rfl) (hfin_ofl _))
      · rintro _ ⟨ofl2, rfl⟩
        -- 10. `if (fd == -1) state->fd = open(...); else { fcntl...; state->fd = fd; }`
        refine vcStmtListGen_split1 (gzOpenFdInv prog m os gzBid pathBid modeB pathB curOff pathOff lenBv plen' fdVal excl ofl2 modeV lvl strat dir') (by intro _; rfl) (by intro _; rfl) ?_ ?_
        · rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨rfl, List.not_mem_nil, Val.noConfusion, vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_eq ?_)⟩
          by_cases hfdm1 : fdVal = BitVec.ofInt 32 (-1)
          · rw [hfdm1]; apply vcBranch_int_ne_zero (by decide); unfold vcStmtGen
            refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _) (by decide) ?_
            unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_open ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
            refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            rw [vcCallArgs_cons_mk, vcExprR_cast_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
            refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; apply vcCast_ptr_ptr
            rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
            refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
            rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
            refine ⟨⟨LibGlobalsOk.validErrno (hlib_eff heff14), pathB, pathOff, plen, ofl2, [.int .i32 (BitVec.ofInt 32 438)],
              by gz_ext_args2, hplen14⟩, ?_⟩
            rintro rv_op m15 os15 ⟨heop15, fdOp, _, rfl⟩; have hos15 := heop15.1; subst os15
            have heff15 := OSLocalEffect.step_errnoOnly_valid heff14 (LibGlobalsOk.validErrno (hlib_eff heff14)) heop15
            have hsat15 := hsat14.of_blocks_eq (heop15.2.2.1 gzBid hgz_ne_err)
            gz_write_direct hsat15, "fd"; apply vcCast_i32; refine ⟨vst_int _, fun m16 _ hsat16 hmut16 => ?_⟩
            obtain ⟨gzBlk16, hgb16, hm16, _⟩ := hmut16.2.2 gzBlk12 ((heop15.2.2.1 gzBid hgz_ne_err).trans hgb14)
            exact ⟨rfl, rfl, _, gzBlk16, pBlk14, rfl, hgb16, hm16.2.2.2.1.trans (hm12.2.2.2.1.trans hgkD), hm16.2.2.1.trans (hm12.2.2.1.trans hgpD), hm16.1 ▸ hm12.1 ▸ hgsD, hm16.2.1 ▸ hm12.2.1 ▸ hgaD,
              (hmut16.2.1 pathBid hp_ne_gz).trans ((heop15.2.2.1 pathBid hp_ne_err).trans hp_m14), hp_kind14, hp_perm14,
              by rwa [strlenAt_of_blocks_eq ((hmut16.2.1 pathBid hp_ne_gz).trans (heop15.2.2.1 pathBid hp_ne_err))], hsat16,
              OSLocalEffect.step_fresh_block_mut heff15 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut16 (Option.isSome_iff_exists.mpr ⟨_, (heop15.2.2.1 gzBid hgz_ne_err).trans hgb14⟩))⟩
          · simp only [BitVec.toInt_inj, hfdm1, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
            let J_fc : SymState → Prop := fun sC => sC.stack = [] ∧ sC.os = os ∧
              sC.regs = gzOpenRegs excl ofl2 (.int .u64 lenBv) gzBid modeB pathB curOff pathOff fdVal ∧
              sC.mem.blocks gzBid = some gzBlk12 ∧ sC.mem.blocks pathBid = some pBlk14 ∧ sC.mem.strlenAt pathBid 0 = some plen' ∧
              StructAt prog.tags sC.mem gzBid 0 gzStateSchema true (FieldVals.set (gzOpenVals modeV lvl strat dir') "path" (.ptr pathBid 0)) ∧
              OSLocalEffect m sC.mem os os [] (fun _ => False) (fun b => b = gzBid ∨ b = pathBid) (fun _ => False)
            have hdo_fcntl : ∀ {k1 : ContPost} {mSet mGet mFlag : Option String} (sC : SymState) (cmdSet cmdGet flagLit : Int) (flagBase : LitRadix), J_fc sC →
                k1.normal = J_fc →
                vcStmtGen true prog zlibPointerConfig (gzOpenSpecs h userExt).toContracts prog.globalEnv (.typedef "gzFile" (.ptr (.structTy "gzFile_s")))
                  k1 sC (.expr (.call (.var "fcntl") [.var "fd", .lit cmdSet .i32 .none .dec mSet, .binary .bitOr (.call (.var "fcntl") [.var "fd", .lit cmdGet .i32 .none .dec mGet]) (.lit flagLit .i32 .none flagBase mFlag)])) := by
              rintro k1 mSet mGet mFlag ⟨rC, stkC, mC, osC⟩ cmdSet cmdGet flagLit flagBase ⟨hstkC, hosC, hregsC, hgbC, hpC, hplC, hsatC, heffC⟩ hk1n
              dsimp only at hstkC hosC hregsC hgbC hpC hplC hsatC heffC; subst stkC; subst osC; subst rC
              unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_fcntl ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
              refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
              rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_binary_mk, vcExprR_call_mk, vcExprR_var_mk]
              dsimp only [gzOpenRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
              refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_fcntl ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
              refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
              rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
              refine ⟨⟨LibGlobalsOk.validErrno (hlib_eff heffC), fdVal, BitVec.ofInt 32 cmdGet, [], by gz_ext_args2⟩, ?_⟩
              rintro _ mF1 osF1 ⟨hef1, fgRet, rfl⟩; have hosF1 := hef1.1; subst osF1
              have heffF1 := OSLocalEffect.step_errnoOnly_valid heffC (LibGlobalsOk.validErrno (hlib_eff heffC)) hef1
              rw [vcExprR_lit_mk]; refine vcBinary_i32_bit (Or.inl rfl) ?_; rw [vcCallArgs_nil_mk]
              refine ⟨⟨LibGlobalsOk.validErrno (hlib_eff heffF1), fdVal, BitVec.ofInt 32 cmdSet, [.int .i32 (BitVec.ofInt 32 fgRet.toInt ||| BitVec.ofInt 32 flagLit)], by gz_ext_args2⟩, ?_⟩
              rintro _ mF2 osF2 ⟨hef2, _, rfl⟩; have hosF2 := hef2.1; subst osF2
              have hgbeq := (hef2.2.2.1 gzBid hgz_ne_err).trans (hef1.2.2.1 gzBid hgz_ne_err); have hpeq := (hef2.2.2.1 pathBid hp_ne_err).trans (hef1.2.2.1 pathBid hp_ne_err)
              rw [hk1n]
              exact ⟨rfl, rfl, rfl, hgbeq.trans hgbC, hpeq.trans hpC, by rwa [strlenAt_of_blocks_eq hpeq], hsatC.of_blocks_eq hgbeq, OSLocalEffect.step_errnoOnly_valid heffF1 (LibGlobalsOk.validErrno (hlib_eff heffF1)) hef2⟩
            unfold vcStmtGen; have hJ14 : J_fc { regs := _, stack := [], mem := m14, os := os } := ⟨rfl, rfl, rfl, hgb14, hp_m14, hplen'_str, hsat14, heff14⟩
            refine vcStmtListGen_split1 J_fc (by intro _; rfl) (by intro _; rfl)
              (by unfold vcStmtGen; gz_steps h; refine vcBinary_i32_bit (Or.inr rfl) ?_; unfold vcBranch; dsimp only [vcTruthy]; exact ⟨fun _ => hdo_fcntl _ 4 3 4 .hex hJ14 rfl, fun _ => hJ14⟩) ?_
            rintro ⟨rC1, stkC1, mC1, osC1⟩ ⟨hstk1, hos1, hregs1, hgb1, hp1, hpl1, hsat1, heff1⟩; dsimp only at hstk1 hos1 hregs1 hgb1 hp1 hpl1 hsat1 heff1; subst stkC1; subst osC1; subst rC1
            have hJC1' : J_fc { regs := _, stack := [], mem := mC1, os := os } := ⟨rfl, rfl, rfl, hgb1, hp1, hpl1, hsat1, heff1⟩
            refine vcStmtListGen_split1 J_fc (by intro _; rfl) (by intro _; rfl)
              (by unfold vcStmtGen; gz_steps h; refine vcBinary_i32_bit (Or.inr rfl) ?_; unfold vcBranch; dsimp only [vcTruthy]; exact ⟨fun _ => hdo_fcntl _ 2 1 1 .dec hJC1' rfl, fun _ => hJC1'⟩) ?_
            rintro ⟨rC2, stkC2, mC2, osC2⟩ ⟨hstk2, hos2, hregs2, hgb2, hp2, hpl2, hsat2, heff2⟩; dsimp only at hstk2 hos2 hregs2 hgb2 hp2 hpl2 hsat2 heff2; subst stkC2; subst osC2; subst rC2
            rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; gz_write_discard h, hsat2, "fd"; apply vcCast_i32; refine ⟨vst_int _, fun m16 _ hsat16 hmut16 => ?_⟩
            obtain ⟨gzBlk16, hgb16, hm16, _⟩ := hmut16.2.2 gzBlk12 hgb2; (try dsimp only); rw [exitBlock_same_len]
            exact ⟨rfl, rfl, fdVal, gzBlk16, pBlk14, rfl, hgb16, hm16.2.2.2.1.trans (hm12.2.2.2.1.trans hgkD), hm16.2.2.1.trans (hm12.2.2.1.trans hgpD), hm16.1 ▸ hm12.1 ▸ hgsD, hm16.2.1 ▸ hm12.2.1 ▸ hgaD,
              (hmut16.2.1 pathBid hp_ne_gz).trans hp2, hp_kind14, hp_perm14, by rwa [strlenAt_of_blocks_eq (hmut16.2.1 pathBid hp_ne_gz)], hsat16,
              OSLocalEffect.step_fresh_block_mut heff2 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut16 (Option.isSome_iff_exists.mpr ⟨_, hgb2⟩))⟩
        · exact gz_open_tail5_vc h userExt hlib hgz_none_m hp_none_m hp_ne_gz hgz_ne_err hp_ne_err hmode_nz hdir_r hdir_w hk

end Zlib.Proof
