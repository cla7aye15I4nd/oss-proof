import Nghttp3.Proof.ConvBswap

namespace Nghttp3.Proof.Conv

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Spec Nghttp3.Conv Nghttp3.Str Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.LoopFreeTerm

/-! ## Polymorphic Frame Helpers (Zero Anonymous Metavars!) -/

private theorem rot_slot2 {A B C : PProp} :
    (A ∗ B ∗ pemp) ∗ C ⊢ B ∗ (A ∗ C) := by pcm_cancel

private theorem prep_cpymem {b : BlockId} {bm : BlockMeta} {P D R S Q U : PProp} :
    P ∗ (D ∗ BlockInfo b bm ∗ R) ∗ (S ∗ Q ∗ U) ⊢
    (P ∗ Q ∗ BlockInfo b bm ∗ U ∗ R) ∗ (D ∗ BlockInfo b bm ∗ S) := by pcm_cancel

private theorem post_cpymem {Q1 Q2 RawD RawS D B S : PProp} :
    (Q1 ∗ Q2 ∗ RawD ∗ RawS) ∗ (D ∗ B ∗ S) ⊢
    ((D ∗ B ∗ RawS) ∗ (S ∗ Q1 ∗ RawD)) ∗ Q2 := by pcm_cancel

private theorem pull_bytesAt_2 {A B C : PProp} :
    A ∗ (B ∗ C) ⊢ B ∗ C ∗ A := by pcm_cancel

private theorem rot_put_uvarint_case0_live {A B C D E : PProp} :
    A ∗ ((B ∗ C ∗ pemp) ∗ D ∗ E) ⊢ D ∗ (A ∗ B ∗ C ∗ E) := by pcm_cancel

private theorem rot_put_uvarint_case0_uninit {b : BlockId} {bm : BlockMeta} {A B C E : PProp} :
    BlockInfo b bm ∗ (A ∗ B ∗ C ∗ E) ⊢ (BlockInfo b bm ∗ E) ∗ (A ∗ B ∗ C) := by pcm_cancel

private theorem rot_put_uvarint_case0_inc {b : BlockId} {bm : BlockMeta} {A B C E : PProp} :
    BlockInfo b bm ∗ (A ∗ B ∗ C ∗ E) ⊢ B ∗ (BlockInfo b bm ∗ E ∗ A ∗ C) := by pcm_cancel

private theorem rot_put_uvarint_case0_any' {b : BlockId} {bm : BlockMeta} {B E A C : PProp} :
    B ∗ (BlockInfo b bm ∗ E ∗ A ∗ C) ⊢ (BlockInfo b bm ∗ E) ∗ (BlockInfo b bm ∗ B ∗ A ∗ C) := by
  pcm_cancel

private theorem rot_put_uvarint_case0_drop {A B C D E F : PProp} :
    (A ∗ B) ∗ (C ∗ D ∗ E ∗ F) ⊢ (C ∗ B ∗ D ∗ E ∗ F) ∗ A := by pcm_cancel

private theorem prep_put_be {P A B C D E : PProp} :
    P ∗ A ∗ ((B ∗ C ∗ pemp) ∗ D ∗ E) ⊢ (P ∗ D ∗ E) ∗ (A ∗ B ∗ C) := by pcm_cancel

private theorem rot_put_uvarint_orEq_ex {A B C : PProp} :
    (A ∗ B) ∗ C ⊢ A ∗ (B ∗ C) := by pcm_cancel

private theorem rot_put_uvarint_orEq_after {S B P R : PProp} :
    S ∗ B ∗ P ∗ R ⊢ B ∗ P ∗ (S ∗ R) := by pcm_cancel

private theorem prep_cpymem_memcpy {P A B C D E : PProp} :
    P ∗ A ∗ (B ∗ C ∗ D ∗ E) ⊢ (P ∗ B ∗ C ∗ D ∗ E) ∗ A := by pcm_cancel

private theorem rot_cpymem_live {A B C D E : PProp} :
    (A ∗ B ∗ C ∗ D) ∗ E ⊢ A ∗ (C ∗ B ∗ D ∗ E) := by pcm_cancel

private theorem rot_cpymem_raw {A B C D E : PProp} :
    A ∗ (B ∗ C ∗ D ∗ E) ⊢ (A ∗ B) ∗ (C ∗ D ∗ E) := by pcm_cancel

private theorem rot_case1_slots {B BI E A C : PProp} :
    B ∗ (BI ∗ E ∗ A ∗ C) ⊢ B ∗ C ∗ (BI ∗ E ∗ A) := by pcm_cancel

private theorem rot_case1_varN {B BI E A C : PProp} :
    B ∗ (BI ∗ E ∗ A ∗ C) ⊢ C ∗ (B ∗ BI ∗ E ∗ A) := by pcm_cancel

private theorem stackSlot_ne_stackSlot {tags : TypeEnv} {m : Mem} {b1 b2 : BlockId}
    {t1 t2 : CTy} {v1 v2 : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlot tags b1 t1 v1 ∗ StackSlot tags b2 t2 v2 ∗ R) F) : b1 ≠ b2 := by
  intro heq; subst heq
  have h1 : PCMSt m (StackSlot tags b1 t1 v1 ∗ StackSlot tags b1 t2 v2) F :=
    (hs.conseq (psep_assoc _ _ _).mpr).drop_right
  unfold StackSlot at h1
  obtain ⟨bm1, h1⟩ := PCMSt.elim_exists_sep h1
  obtain ⟨⟨_, _, _, _⟩, h1⟩ := (h1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have h2 := h1.conseq (psep_comm _ _).mp
  obtain ⟨bm2, h2⟩ := PCMSt.elim_exists_sep h2
  obtain ⟨⟨_, _, _, _⟩, h2⟩ := (h2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hrot : ∀ {A B C D : PProp}, (A ∗ B) ∗ (C ∗ D) ⊢ (A ∗ C) ∗ (B ∗ D) := fun {_ _ _ _} => by pcm_cancel
  have hd : PCMSt m (Dealloc b1 bm2.size .stack ∗ Dealloc b1 bm1.size .stack) F :=
    (h2.conseq hrot).drop_right
  obtain ⟨_, ⟨x, y, hcompat, _, rfl, rfl⟩, _, _⟩ := hd
  rcases hcompat.2.2 b1 with hx | hy
  · simp [Heaplet.deallocOnly] at hx
  · simp [Heaplet.deallocOnly] at hy

private theorem pcm_full_raw_ne_raw {m : Mem} {b1 b2 o2 : Nat} {q : Frac} {bs1 bs2 : List MemByte}
    {R : PProp} {F : Heaplet} (ho : o2 < bs1.length) (hne : 0 < bs2.length)
    (hs : PCMSt m (PointsToRaw b1 0 Frac.full bs1 ∗ PointsToRaw b2 o2 q bs2 ∗ R) F) : b1 ≠ b2 := by
  intro heq; subst heq
  have h0 : PCMSt m (PointsToRaw b1 0 Frac.full bs1 ∗ PointsToRaw b1 o2 q bs2) F :=
    (hs.conseq (psep_assoc _ _ _).mpr).drop_right
  obtain ⟨_, ⟨h1, h2, hcompat, _, rfl, rfl⟩, _, _⟩ := h0
  have e1 : (Heaplet.bytesSlice b1 0 Frac.full bs1).bytes (b1, o2) = some (Frac.full, bs1[o2]'ho) := by
    simp [Heaplet.bytesSlice, ho]
  have e2 : (Heaplet.bytesSlice b1 o2 q bs2).bytes (b1, o2) = some (q, bs2[0]'hne) := by
    simp [Heaplet.bytesSlice, hne]
  have hc := (hcompat.1 (b1, o2) Frac.full _ q _ e1 e2).1
  simp only [Frac.Compat, Frac.full] at hc; have := q.numPos; omega

private theorem stackSlot_ptr_ne_uninit1 {tags : TypeEnv} {m : Mem} {b1 b2 o2 : Nat}
    {el : CTy} {v : Val} {bm2 : BlockMeta} {R : PProp} {F : Heaplet} (hhi : o2 + 1 ≤ bm2.size)
    (hs : PCMSt m (StackSlot tags b1 (.ptr el) v ∗ BlockInfo b2 bm2 ∗ Uninit b2 o2 1 ∗ R) F) :
    b1 ≠ b2 := by
  intro heq; subst heq
  unfold StackSlot at hs
  obtain ⟨bm1, hs1⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨⟨_, _, hsz1, _⟩, hs2⟩ := (hs1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs3 : PCMSt m ((BlockInfo b1 bm1 ∗ BlockInfo b1 bm2) ∗
      (PointsTo tags b1 0 Frac.full (CTy.ptr el).stripConst v ∗ Uninit b1 o2 1 ∗ Dealloc b1 bm1.size .stack ∗ R)) F :=
    hs2.conseq (by pcm_cancel)
  have hs4 := hs3.conseq (psep_mono_left (BlockInfo_agree b1 bm1 bm2))
  obtain ⟨hbm, hs5⟩ := (hs4.conseq (psep_assoc _ _ _).mp).elim_pure_left
  subst hbm
  have hsP : PCMSt m (PointsTo tags b1 0 Frac.full (CTy.ptr el).stripConst v ∗ Uninit b1 o2 1 ∗ (BlockInfo b1 bm1 ∗ Dealloc b1 bm1.size .stack ∗ R)) F :=
    hs5.conseq (by pcm_cancel)
  unfold PointsTo at hsP
  obtain ⟨bm1', hsP1⟩ := PCMSt.elim_exists_sep hsP
  obtain ⟨bs1, hsP2⟩ := PCMSt.elim_exists_sep hsP1
  obtain ⟨⟨henc, _, _⟩, hsP3⟩ := (hsP2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hsU : PCMSt m (Uninit b1 o2 1 ∗ (PointsToRaw b1 0 Frac.full bs1 ∗ BlockInfo b1 bm1' ∗ BlockInfo b1 bm1 ∗ Dealloc b1 bm1.size .stack ∗ R)) F :=
    hsP3.conseq (by pcm_cancel)
  unfold Uninit UninitFrac at hsU
  obtain ⟨bs2, hsU1⟩ := PCMSt.elim_exists_sep hsU
  obtain ⟨hlen2, hsU2⟩ := (hsU1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hlen1 : bs1.length = 8 := by
    have h1 := encodeTyped?_length tags henc
    have h2 : sizeofTy tags (CTy.ptr el).stripConst = 8 := sizeofTy_scalar tags (rfl : scalarKind? (CTy.ptr el).stripConst = some .ptr)
    omega
  have hsz1' : bm1.size = 8 := by
    have h2 : sizeofTy tags (.ptr el) = 8 := sizeofTy_scalar tags (rfl : scalarKind? (.ptr el) = some .ptr)
    omega
  have hrotRaw : ∀ {A B C : PProp}, A ∗ (B ∗ C) ⊢ B ∗ A ∗ C := fun {_ _ _} => by pcm_cancel
  exact pcm_full_raw_ne_raw (by omega) (by omega) (hsU2.conseq hrotRaw) rfl

/-! ## Fast Exact Evaluators for `if (n < K)` & `if (!(n < 2^62))` -/

private theorem applyBinary_u64_lt_i32 (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (t1 t2 : CTy) (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .i32)
    (v : BitVec 64) (K : Nat) (hK : K < 2 ^ 31) :
    applyBinary cfg tags m .lt (.int .u64 v) t1 (.int .i32 (BitVec.ofInt 32 (K : Int))) t2 =
      some (.int .i32 (if v.toNat < K then 1#32 else 0#32), .int .i32) := by
  have hK32 : (BitVec.ofInt 32 (K : Int)).toInt = (K : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hv64 : (BitVec.ofInt 64 (v.toNat : Int)).toNat = v.toNat := by
    simp only [BitVec.toNat_ofInt]; have := v.isLt; omega
  have hK64 : (BitVec.ofInt 64 (K : Int)).toNat = K := by
    simp only [BitVec.toNat_ofInt]; omega
  unfold applyBinary evalIntBinary valAsInt?
  simp only [CTy.isPtr, ht1, ht2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (v.toNat : Int)).toNat : Int) <
      ((BitVec.ofInt 64 (BitVec.ofInt 32 (K : Int)).toInt).toNat : Int)) then 1#32 else 0#32), CTy.int .i32) = _
  rw [hK32, hv64, hK64]
  by_cases h : v.toNat < K
  · have hi : (v.toNat : Int) < (K : Int) := by omega
    simp [h, hi]
  · have hi : ¬ (v.toNat : Int) < (K : Int) := by omega
    simp [h, hi]

private theorem applyBinary_u64_lt_u64 (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (t1 t2 : CTy) (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .u64)
    (v : BitVec 64) (K : Nat) (hK : K < 2 ^ 64) :
    applyBinary cfg tags m .lt (.int .u64 v) t1 (.int .u64 (BitVec.ofInt 64 (K : Int))) t2 =
      some (.int .i32 (if v.toNat < K then 1#32 else 0#32), .int .i32) := by
  have hv64 : (BitVec.ofInt 64 (v.toNat : Int)).toNat = v.toNat := by
    simp only [BitVec.toNat_ofInt]; have := v.isLt; omega
  have hK64 : (BitVec.ofInt 64 (K : Int)).toNat = K := by
    simp only [BitVec.toNat_ofInt]; omega
  have hK64' : (BitVec.ofInt 64 ((BitVec.ofInt 64 (K : Int)).toNat : Int)).toNat = K := by
    rw [hK64, hK64]
  unfold applyBinary evalIntBinary valAsInt?
  simp only [CTy.isPtr, ht1, ht2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (v.toNat : Int)).toNat : Int) <
      ((BitVec.ofInt 64 ((BitVec.ofInt 64 (K : Int)).toNat : Int)).toNat : Int)) then 1#32 else 0#32), CTy.int .i32) = _
  rw [hv64, hK64']
  by_cases h : v.toNat < K
  · have hi : (v.toNat : Int) < (K : Int) := by omega
    simp [h, hi]
  · have hi : ¬ (v.toNat : Int) < (K : Int) := by omega
    simp [h, hi]

private theorem wp_if_u64_lt_i32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {v : BitVec 64} {K : Nat}
    {s : LitSuffix} {r : LitRadix} {o : Option String} {t : CStmt} {f? : Option CStmt}
    {R : PProp} {F : Heaplet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hK : K < 2 ^ 31)
    (hlook : env.lookup x = some (b, u64Ty))
    (hs : PCMSt m (StackSlot prog.tags b u64Ty (.int .u64 v) ∗ R) F)
    (hk : WP prog cfg ext n (.running (.stmt (if v.toNat < K then t else f?.getD .nop)) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.ifStmt (.binary .lt (.var x) (.lit (K : Int) .i32 s r o)) t f?)) env blks m os k) Φ := by
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.read_var_stackSlot hlook rfl rfl rfl hs (fun _ => ?_)
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, ofIntCast]
    exact congrArg (Option.map _) (applyBinary_u64_lt_i32 cfg prog.tags m u64Ty.decay (.int .i32) rfl rfl v K hK)) ?_
  by_cases hlt : v.toNat < K
  · simp only [hlt, ↓reduceIte] at hk ⊢
    exact WP.of_det rfl hk
  · simp only [hlt, ↓reduceIte] at hk ⊢
    exact WP.of_det rfl hk

private theorem wp_if_not_u64_lt_u64_false {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {v : BitVec 64} {K : Nat}
    {s : LitSuffix} {r : LitRadix} {o : Option String} {t : CStmt}
    {R : PProp} {F : Heaplet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hK : K < 2 ^ 64) (hlt : v.toNat < K)
    (hlook : env.lookup x = some (b, u64Ty))
    (hs : PCMSt m (StackSlot prog.tags b u64Ty (.int .u64 v) ∗ R) F)
    (hk : WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.ifStmt (.unary .logNot (.paren (.binary .lt (.var x) (.lit (K : Int) .u64 s r o)))) t none))
        env blks m os k) Φ := by
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.read_var_stackSlot hlook rfl rfl rfl hs (fun _ => ?_)
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, ofIntCast]
    exact congrArg (Option.map _) (applyBinary_u64_lt_u64 cfg prog.tags m u64Ty.decay (.int .u64) rfl rfl v K hK)) ?_
  simp only [hlt, ↓reduceIte]
  refine WP.of_exprPure rfl ?_
  exact WP.of_det rfl hk

/-! ## 3. Verified `SepLogic.PCM` Specs & Proofs for All 9 Functions of `nghttp3_conv.c` + `nghttp3_cpymem` -/

/-! ### 3.1 `nghttp3_ord_stream_id` (Internal Helper, Proved via `AutoPCM`) -/

def ordStreamIdSpec : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_ord_stream_id.params.map (·.ty)
  retTy := convTU_fn_nghttp3_ord_stream_id.retTy
  ghost := BitVec 64
  pre := fun g args => ⌜args = [.int .i64 g]⌝
  post := fun _ _ rv => ⌜∃ v : BitVec 64, rv = .int .u64 v⌝

theorem ord_stream_id_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_ord_stream_id" convTU_fn_nghttp3_ord_stream_id ordStreamIdSpec := by
  pcm_enter
  have ⟨hargs, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; injection ha1 with _ hge; subst _bv
  pcm_steps
  exact ⟨rfl, _, HEq.rfl⟩

/-! ### 3.2 `nghttp3_cpymem` (From `lib/nghttp3_str.c`, Calling Verified `ngMemcpySpec`) -/

def cpymemSpec : PCMFnSpec where
  paramTys := strTU_fn_nghttp3_cpymem.params.map (·.ty)
  retTy := strTU_fn_nghttp3_cpymem.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × List MemByte
  pre := fun g args =>
    let (bd, od, bs, os_, q, bytes) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)),
             .int .u64 (BitVec.ofNat 64 bytes.length)] ∧
      0 < bytes.length ∧
      od + bytes.length < ptrDiffLimit ∧ os_ + bytes.length < ptrDiffLimit⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ od + bytes.length ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜os_ + bytes.length ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    Uninit bd od bytes.length ∗
    PointsToRaw bs os_ q bytes
  post := fun g _ rv =>
    let (bd, od, bs, os_, q, bytes) := g
    ⌜rv = .ptr bd (Int64.ofInt ((od + bytes.length : Nat) : Int))⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ od + bytes.length ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜os_ + bytes.length ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    PointsToRaw bd od Frac.full bytes ∗
    PointsToRaw bs os_ q bytes

theorem cpymem_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfnMemcpy : prog.fns "memcpy" = none)
    (hprotoMemcpy : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false))
    (hlookMemcpy : (prog.fnStatics "nghttp3_cpymem" ++ prog.globalEnv).lookup "memcpy" = none)
    (henum : enumConst? prog.tags "memcpy" = none)
    (hextMemcpy : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out) :
    PCMBodyValid prog cfg ext n "nghttp3_cpymem" strTU_fn_nghttp3_cpymem cpymemSpec := by
  pcm_enter
  rcases _g with ⟨bd, od, bs, os_, q, bytes⟩
  have ⟨⟨hargs, hpos, hlimD, hlimS⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23
  injection ha23 with ha2 ha34
  injection ha34 with ha3
  injection ha3 with _ ha3'
  subst ha1 ha2 ha3'
  pcm_steps
  -- Now at `memcpy` call site (`callArgF "memcpy" ... []`)
  have hlen_lt : bytes.length < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hcoM : coerceCallArgs _m ngMemcpySpec.paramTys ngMemcpySpec.variadic
      (([] ++ [(.ptr bd (Int64.ofInt (od : Int)), (CTy.typedef "uint8_t" (.int .u8)).ptr.decay)] ++
        [(.ptr bs (Int64.ofInt (os_ : Int)), (CTy.typedef "uint8_t" (.int .u8)).const_.ptr.decay)]) ++
        [(.int .u64 (BitVec.ofNat 64 bytes.length), (CTy.typedef "size_t" (.int .u64)).decay)]) =
      some [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)),
            .int .u64 (BitVec.ofNat 64 bytes.length)] := by
    simp [ngMemcpySpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.signed, ofIntCast]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hlen_lt]
  refine WP.call_args_pcm (S := ngMemcpySpec) (bd, od, bs, os_, q, bytes)
    (ngMemcpy_valid hfnMemcpy hextMemcpy n) rfl hcoM
    (_hSt.conseq ((psep_pure_intro_left ⟨rfl, hpos, hlimD, hlimS⟩ (Entails.refl _)).trans prep_cpymem_memcpy))
    trivial ?_
  intro rv m' os' _hStPost _
  dsimp only [ngMemcpySpec] at _hStPost
  obtain ⟨hrv, _hSt⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
  subst hrv
  pcm_steps
  -- Extract `bmD` to prove `evalPtrAdd`
  have _hStD := _hSt.conseq rot_cpymem_live
  obtain ⟨bmD, _hStD⟩ := PCMSt.elim_exists_sep _hStD
  obtain ⟨⟨hrwD, hszD⟩, _hStD⟩ := (_hStD.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hliveD : ∃ blkD, m'.blocks bd = some blkD ∧ BlockMeta.ofBlock blkD = bmD := by
    have hB : PCMSt m' (BlockInfo bd bmD ∗ PointsToRaw bd od Frac.full bytes) _F :=
      (_hStD.conseq rot_cpymem_raw).drop_right
    have hrb := PCMSt.readBytes (hs := hB.drop_left.conseq (psep_emp_right _).mpr) hpos
    unfold Mem.readBytes at hrb
    cases hbd : m'.blocks bd with
    | none => rw [hbd] at hrb; cases hrb
    | some blkD => exact ⟨blkD, rfl, pcmSt_blockInfo_meta hB.drop_right hbd⟩
  have hadd : applyBinary cfg prog.tags m' .add (.ptr bd (Int64.ofInt (od : Int)))
      (CTy.typedef "uint8_t" (.int .u8)).ptr.decay
      (.int .u64 (BitVec.ofNat 64 bytes.length)) (CTy.typedef "size_t" (.int .u64)).decay =
      some (.ptr bd (Int64.ofInt ((od + bytes.length : Nat) : Int)), (CTy.typedef "uint8_t" (.int .u8)).ptr.decay) := by
    obtain ⟨blkD, hbd, hbmD⟩ := hliveD
    have hszEq : blkD.size = bmD.size := by rw [← hbmD]; rfl
    have hsz1 : sizeofTy prog.tags u8Ty = 1 := sizeofTy_scalar prog.tags (rfl : scalarKind? u8Ty = some (.int .u8))
    have hbv : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := by
      simp [Nat.mod_eq_of_lt hlen_lt]
    unfold applyBinary evalPtrAdd valAsInt?
    simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, IntKind.signed, IntKind.bits,
      hbd, hsz1, bind, Option.bind, Option.map]
    rw [hbv]
    have hne0 : ((bytes.length : Int) == 0) = false := beq_false_of_ne (by omega)
    simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [int64_ofNat_toInt (by omega)]
    have hmax : (bytes.length : Int) * max 1 ((1 : Nat) : Int) = (bytes.length : Int) := by simp
    have hcast : (od : Int) + (bytes.length : Int) = ((od + bytes.length : Nat) : Int) := by omega
    have hlo : (0 : Int) ≤ ((od + bytes.length : Nat) : Int) := by omega
    have hhi : ((od + bytes.length : Nat) : Int) ≤ (blkD.size : Int) := by omega
    rw [hmax, hcast]
    simp only [hlo, hhi, decide_true, Bool.and_self, guard_true, pure, Pure.pure]
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) hadd) ?_
  pcm_steps
  have hD : BlockInfo bd bmD ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ od + bytes.length ≤ bm.size⌝ ∗ BlockInfo bd bm :=
    pexists_intro bmD (psep_pure_intro_left ⟨hrwD, hszD⟩ (Entails.refl _))
  exact (psep_mono_left hD).trans (by pcm_cancel)

/-! ### 3.3 `nghttp3_put_uint16be`, `nghttp3_put_uint32be`, `nghttp3_put_uint64be` -/

def putUint16beSpec : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_put_uint16be.params.map (·.ty)
  retTy := convTU_fn_nghttp3_put_uint16be.retTy
  ghost := BlockId × Nat × BitVec 16
  pre := fun g args =>
    let (bp, oP, n) := g
    ⌜args = [.ptr bp (Int64.ofInt (oP : Int)), .int .u16 n] ∧ oP + 2 < ptrDiffLimit⌝ ∗
    (pexists fun bmP => ⌜bmP.perm = .rw ∧ oP + 2 ≤ bmP.size⌝ ∗ BlockInfo bp bmP) ∗
    Uninit bp oP 2
  post := fun g _ rv =>
    let (bp, oP, n) := g
    ⌜rv = .ptr bp (Int64.ofInt ((oP + 2 : Nat) : Int))⌝ ∗
    (pexists fun bmP => ⌜bmP.perm = .rw ∧ oP + 2 ≤ bmP.size⌝ ∗ BlockInfo bp bmP) ∗
    PointsToRaw bp oP Frac.full ((be16Bytes n).map MemByte.byte)

def putUint32beSpec : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_put_uint32be.params.map (·.ty)
  retTy := convTU_fn_nghttp3_put_uint32be.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    let (bp, oP, n) := g
    ⌜args = [.ptr bp (Int64.ofInt (oP : Int)), .int .u32 n] ∧ oP + 4 < ptrDiffLimit⌝ ∗
    (pexists fun bmP => ⌜bmP.perm = .rw ∧ oP + 4 ≤ bmP.size⌝ ∗ BlockInfo bp bmP) ∗
    Uninit bp oP 4
  post := fun g _ rv =>
    let (bp, oP, n) := g
    ⌜rv = .ptr bp (Int64.ofInt ((oP + 4 : Nat) : Int))⌝ ∗
    (pexists fun bmP => ⌜bmP.perm = .rw ∧ oP + 4 ≤ bmP.size⌝ ∗ BlockInfo bp bmP) ∗
    PointsToRaw bp oP Frac.full ((be32Bytes n).map MemByte.byte)

def putUint64beSpec : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_put_uint64be.params.map (·.ty)
  retTy := convTU_fn_nghttp3_put_uint64be.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (bp, oP, n) := g
    ⌜args = [.ptr bp (Int64.ofInt (oP : Int)), .int .u64 n] ∧ oP + 8 < ptrDiffLimit⌝ ∗
    (pexists fun bmP => ⌜bmP.perm = .rw ∧ oP + 8 ≤ bmP.size⌝ ∗ BlockInfo bp bmP) ∗
    Uninit bp oP 8
  post := fun g _ rv =>
    let (bp, oP, n) := g
    ⌜rv = .ptr bp (Int64.ofInt ((oP + 8 : Nat) : Int))⌝ ∗
    (pexists fun bmP => ⌜bmP.perm = .rw ∧ oP + 8 ≤ bmP.size⌝ ∗ BlockInfo bp bmP) ∗
    PointsToRaw bp oP Frac.full ((be64Bytes n).map MemByte.byte)

theorem put_uint16be_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hCpy : PCMFnValid prog cfg ext n "nghttp3_cpymem" cpymemSpec)
    (hprotoCpy : prog.fnProtos "nghttp3_cpymem" = some (.ptr u8Ty, [.ptr u8Ty, .ptr (.const_ u8Ty), .typedef "size_t" (.int .u64)], false))
    (hlookCpy : (prog.fnStatics "nghttp3_put_uint16be" ++ prog.globalEnv).lookup "nghttp3_cpymem" = none)
    (henum : enumConst? prog.tags "nghttp3_cpymem" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_put_uint16be" convTU_fn_nghttp3_put_uint16be putUint16beSpec := by
  pcm_enter
  rcases _g with ⟨bp, oP, v⟩
  have ⟨⟨hargs, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  injection ha2 with _ ha2'; subst ha1 _bv
  have _hSt0 := _hSt.conseq rot_slot2
  refine WP.of_det rfl ?_
  refine wp_stmt_assign_bswap16 rfl rfl rfl rfl _hSt0 ?_
  intro m1 _hSt
  pcm_steps
  have _hStU := _hSt.conseq (psep_mono_left (stackSlot_int_unpack (ik := .u16) rfl))
  obtain ⟨bmN, _hStU'⟩ := PCMSt.elim_exists_sep _hStU
  obtain ⟨⟨hrwN, hkdN, hszN, halN⟩, _hStU'⟩ := (_hStU'.conseq (psep_assoc _ _ _).mp).elim_pure_left
  rw [encodeInt_u16_bswap v] at _hStU'
  have hS : ∀ b, BlockInfo b bmN ⊢ pexists fun bm => ⌜0 + ((be16Bytes v).map MemByte.byte).length ≤ bm.size⌝ ∗ BlockInfo b bm :=
    fun b => pexists_intro bmN (psep_pure_intro_left (by simp [be16Bytes, hszN, IntKind.bytes, IntKind.bits]) (Entails.refl _))
  have hlimS : 0 + ((be16Bytes v).map MemByte.byte).length < ptrDiffLimit := by
    simp [be16Bytes, ptrDiffLimit_val]
  refine WP.call_args_pcm (S := cpymemSpec) (bp, oP, _, 0, Frac.full, (be16Bytes v).map MemByte.byte)
    hCpy rfl
    (by simp [cpymemSpec, strTU_fn_nghttp3_cpymem, coerceCallArgs, castVal, CTy.decay, CTy.unqual,
          CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast, be16Bytes, bindingFn?,
          sizeofTy_scalar prog.tags (rfl : scalarKind? (.typedef "uint16_t" (.int .u16)) = some (.int .u16)),
          ScalarKind.bytes, IntKind.bytes, IntKind.bits])
    (_hStU'.conseq ((psep_pure_intro_left ⟨rfl, by simp [be16Bytes], hlim, hlimS⟩ (Entails.refl _)).trans
      (prep_cpymem.trans (psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_left (hS _))))))))
    trivial ?_
  intro rv m' os' _hStPost _
  dsimp only [cpymemSpec] at _hStPost
  obtain ⟨hrv, _hSt⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
  have hpack : ∀ b, Dealloc b IntKind.u16.bytes .stack ∗ BlockInfo b bmN ∗ PointsToRaw b 0 Frac.full ((be16Bytes v).map MemByte.byte) ⊢
      StackSlot prog.tags b (.typedef "uint16_t" (.int .u16)) (.int .u16 (bswap16BV v)) := fun b => by
    rw [← encodeInt_u16_bswap v]; exact stackSlot_int_pack rfl hrwN hkdN hszN halN
  have _hSt'' := (_hSt.conseq (post_cpymem.trans (psep_mono_left (psep_mono_left (hpack _))))).drop_right
  pcm_steps

theorem put_uint32be_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hCpy : PCMFnValid prog cfg ext n "nghttp3_cpymem" cpymemSpec)
    (hprotoCpy : prog.fnProtos "nghttp3_cpymem" = some (.ptr u8Ty, [.ptr u8Ty, .ptr (.const_ u8Ty), .typedef "size_t" (.int .u64)], false))
    (hlookCpy : (prog.fnStatics "nghttp3_put_uint32be" ++ prog.globalEnv).lookup "nghttp3_cpymem" = none)
    (henum : enumConst? prog.tags "nghttp3_cpymem" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_put_uint32be" convTU_fn_nghttp3_put_uint32be putUint32beSpec := by
  pcm_enter
  rcases _g with ⟨bp, oP, v⟩
  have ⟨⟨hargs, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  injection ha2 with _ ha2'; subst ha1 _bv
  have _hSt0 := _hSt.conseq rot_slot2
  refine WP.of_det rfl ?_
  refine wp_stmt_assign_bswap32 rfl rfl rfl _hSt0 ?_
  intro m1 _hSt
  pcm_steps
  have _hStU := _hSt.conseq (psep_mono_left (stackSlot_int_unpack (ik := .u32) rfl))
  obtain ⟨bmN, _hStU'⟩ := PCMSt.elim_exists_sep _hStU
  obtain ⟨⟨hrwN, hkdN, hszN, halN⟩, _hStU'⟩ := (_hStU'.conseq (psep_assoc _ _ _).mp).elim_pure_left
  rw [encodeInt_u32_bswap v] at _hStU'
  have hS : ∀ b, BlockInfo b bmN ⊢ pexists fun bm => ⌜0 + ((be32Bytes v).map MemByte.byte).length ≤ bm.size⌝ ∗ BlockInfo b bm :=
    fun b => pexists_intro bmN (psep_pure_intro_left (by simp [be32Bytes, hszN, IntKind.bytes, IntKind.bits]) (Entails.refl _))
  have hlimS : 0 + ((be32Bytes v).map MemByte.byte).length < ptrDiffLimit := by
    simp [be32Bytes, ptrDiffLimit_val]
  refine WP.call_args_pcm (S := cpymemSpec) (bp, oP, _, 0, Frac.full, (be32Bytes v).map MemByte.byte)
    hCpy rfl
    (by simp [cpymemSpec, strTU_fn_nghttp3_cpymem, coerceCallArgs, castVal, CTy.decay, CTy.unqual,
          CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast, be32Bytes, bindingFn?,
          sizeofTy_scalar prog.tags (rfl : scalarKind? (.typedef "uint32_t" (.int .u32)) = some (.int .u32)),
          ScalarKind.bytes, IntKind.bytes, IntKind.bits])
    (_hStU'.conseq ((psep_pure_intro_left ⟨rfl, by simp [be32Bytes], hlim, hlimS⟩ (Entails.refl _)).trans
      (prep_cpymem.trans (psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_left (hS _))))))))
    trivial ?_
  intro rv m' os' _hStPost _
  dsimp only [cpymemSpec] at _hStPost
  obtain ⟨hrv, _hSt⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
  have hpack : ∀ b, Dealloc b IntKind.u32.bytes .stack ∗ BlockInfo b bmN ∗ PointsToRaw b 0 Frac.full ((be32Bytes v).map MemByte.byte) ⊢
      StackSlot prog.tags b (.typedef "uint32_t" (.int .u32)) (.int .u32 (bswap32BV v)) := fun b => by
    rw [← encodeInt_u32_bswap v]; exact stackSlot_int_pack rfl hrwN hkdN hszN halN
  have _hSt'' := (_hSt.conseq (post_cpymem.trans (psep_mono_left (psep_mono_left (hpack _))))).drop_right
  pcm_steps

theorem put_uint64be_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hCpy : PCMFnValid prog cfg ext n "nghttp3_cpymem" cpymemSpec)
    (hprotoCpy : prog.fnProtos "nghttp3_cpymem" = some (.ptr u8Ty, [.ptr u8Ty, .ptr (.const_ u8Ty), .typedef "size_t" (.int .u64)], false))
    (hlookCpy : (prog.fnStatics "nghttp3_put_uint64be" ++ prog.globalEnv).lookup "nghttp3_cpymem" = none)
    (henum : enumConst? prog.tags "nghttp3_cpymem" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_put_uint64be" convTU_fn_nghttp3_put_uint64be putUint64beSpec := by
  pcm_enter
  rcases _g with ⟨bp, oP, v⟩
  have ⟨⟨hargs, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  injection ha2 with _ ha2'; subst ha1 _bv
  have _hSt0 := _hSt.conseq rot_slot2
  refine WP.of_det rfl ?_
  refine wp_stmt_assign_bswap64 rfl rfl rfl _hSt0 ?_
  intro m1 _hSt
  pcm_steps
  have _hStU := _hSt.conseq (psep_mono_left (stackSlot_int_unpack (ik := .u64) rfl))
  obtain ⟨bmN, _hStU'⟩ := PCMSt.elim_exists_sep _hStU
  obtain ⟨⟨hrwN, hkdN, hszN, halN⟩, _hStU'⟩ := (_hStU'.conseq (psep_assoc _ _ _).mp).elim_pure_left
  rw [encodeInt_u64_bswap v] at _hStU'
  have hS : ∀ b, BlockInfo b bmN ⊢ pexists fun bm => ⌜0 + ((be64Bytes v).map MemByte.byte).length ≤ bm.size⌝ ∗ BlockInfo b bm :=
    fun b => pexists_intro bmN (psep_pure_intro_left (by simp [be64Bytes, hszN, IntKind.bytes, IntKind.bits]) (Entails.refl _))
  have hlimS : 0 + ((be64Bytes v).map MemByte.byte).length < ptrDiffLimit := by
    simp [be64Bytes, ptrDiffLimit_val]
  refine WP.call_args_pcm (S := cpymemSpec) (bp, oP, _, 0, Frac.full, (be64Bytes v).map MemByte.byte)
    hCpy rfl
    (by simp [cpymemSpec, strTU_fn_nghttp3_cpymem, coerceCallArgs, castVal, CTy.decay, CTy.unqual,
          CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast, be64Bytes, bindingFn?,
          sizeofTy_scalar prog.tags (rfl : scalarKind? (.typedef "uint64_t" (.int .u64)) = some (.int .u64)),
          ScalarKind.bytes, IntKind.bytes, IntKind.bits])
    (_hStU'.conseq ((psep_pure_intro_left ⟨rfl, by simp [be64Bytes], hlim, hlimS⟩ (Entails.refl _)).trans
      (prep_cpymem.trans (psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_left (hS _))))))))
    trivial ?_
  intro rv m' os' _hStPost _
  dsimp only [cpymemSpec] at _hStPost
  obtain ⟨hrv, _hSt⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
  have hpack : ∀ b, Dealloc b IntKind.u64.bytes .stack ∗ BlockInfo b bmN ∗ PointsToRaw b 0 Frac.full ((be64Bytes v).map MemByte.byte) ⊢
      StackSlot prog.tags b (.typedef "uint64_t" (.int .u64)) (.int .u64 (bswap64BV v)) := fun b => by
    rw [← encodeInt_u64_bswap v]; exact stackSlot_int_pack rfl hrwN hkdN hszN halN
  have _hSt'' := (_hSt.conseq (post_cpymem.trans (psep_mono_left (psep_mono_left (hpack _))))).drop_right
  pcm_steps

/-! ### 3.4 `nghttp3_get_uvarintlen` (Public API) -/

def getUvarintLenSpec : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_get_uvarintlen.params.map (·.ty)
  retTy := convTU_fn_nghttp3_get_uvarintlen.retTy
  ghost := BlockId × Nat × BlockMeta × Frac × UInt8
  pre := fun g args =>
    let (bp, oP, bmP, q, b0) := g
    ⌜args = [.ptr bp (Int64.ofInt (oP : Int))] ∧ oP + 1 ≤ bmP.size ∧ oP + 1 < ptrDiffLimit⌝ ∗
    BlockInfo bp bmP ∗ BytesAt bp oP q [b0]
  post := fun g _ rv =>
    let (bp, oP, bmP, q, b0) := g
    ⌜rv = .int .u64 (BitVec.ofNat 64 (uvarintLen b0))⌝ ∗
    BlockInfo bp bmP ∗ BytesAt bp oP q [b0]

theorem get_uvarintlen_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_get_uvarintlen" convTU_fn_nghttp3_get_uvarintlen getUvarintLenSpec := by
  pcm_enter
  rcases _g with ⟨bp, oP, bmP, q, b0⟩
  have ⟨⟨hargs, hszP, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  pcm_step
  refine WP.deref_read_bytesAt_u8 (b := bp) (o := oP) (i := 0) (bm := bmP) (q := q) (bs := [b0])
    rfl rfl (Nat.zero_lt_succ _) rfl (_hSt.conseq pull_bytesAt_2) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hshr6 : applyBinary cfg prog.tags _m .shr (.int .u8 (BitVec.ofNat 8 b0.toNat)) (.int .u8)
      (.int .i32 (BitVec.ofInt 32 6)) (.int .i32) =
      some (.int .i32 ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0.toNat).toNat : Int)).sshiftRight 6), .int .i32) := by
    have hp : IntKind.u8.promote = .i32 := rfl
    have h6 : (BitVec.ofInt 32 6).toInt = 6 := by decide
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hp, IntKind.signed, IntKind.bits, h6, bind, Option.bind, pure, Pure.pure]
    rfl
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) hshr6) ?_
  -- Prove shift arithmetic: `(1U << (b0 >> 6))` = `uvarintLen b0`
  have hlt : b0.toNat < 256 := b0.toBitVec.isLt
  have hsh : ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0.toNat).toNat : Int)).sshiftRight 6).toInt = ((b0.toNat / 64 : Nat) : Int) := by
    have hb0n : (BitVec.ofNat 8 b0.toNat).toNat = b0.toNat := Nat.mod_eq_of_lt hlt
    rw [hb0n]
    have h32 : (BitVec.ofInt 32 (b0.toNat : Int)).toNat = b0.toNat := by rw [BitVec.toNat_ofInt]; omega
    have hmsb : (BitVec.ofInt 32 (b0.toNat : Int)).msb = false := by
      rw [BitVec.msb_eq_decide, h32]; exact decide_eq_false (by omega)
    rw [BitVec.sshiftRight_eq_of_msb_false hmsb, BitVec.toInt_eq_toNat_of_lt]
    · simp only [BitVec.toNat_ushiftRight, h32, nat_shiftRight_eq_div]
    · simp only [BitVec.toNat_ushiftRight, h32, nat_shiftRight_eq_div]; omega
  have hbin : applyBinary cfg prog.tags _m .shl (.int .u32 1#32) (.int .u32)
      (.int .i32 ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0.toNat).toNat : Int)).sshiftRight 6)) (.int .i32) =
      some (.int .u32 (BitVec.ofNat 32 (uvarintLen b0)), .int .u32) := by
    have hp : IntKind.u32.promote = .u32 := rfl
    have h1 : (0 : Int) ≤ ((b0.toNat / 64 : Nat) : Int) := by omega
    have h2 : ((b0.toNat / 64 : Nat) : Int) < ((32 : Nat) : Int) := by omega
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hp, IntKind.signed, IntKind.bits, hsh, h1, h2, decide_true, Bool.and_self, guard_true,
      bind, Option.bind, pure, Pure.pure, Int.toNat_natCast]
    change some (Val.int .u32 (BitVec.ofInt 32 ((1#32 : BitVec 32).toNat : Int) <<< (b0.toNat / 64)), CTy.int .u32) = _
    congr 2; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofNat,
      uvarintLen, nat_shiftRight_eq_div, nat_shiftLeft_eq_mul]
    rfl
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) hbin) ?_
  pcm_steps
  refine psep_pure_intro_left ?_ (Entails.refl _)
  congr 1; apply BitVec.eq_of_toNat_eq
  have hle : uvarintLen b0 ≤ 8 := by
    rcases uvarintLen_cases b0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofInt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : uvarintLen b0 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : uvarintLen b0 < 2 ^ 64)]
  omega

/-! ### 3.5 `nghttp3_put_uvarintlen` (Public API) -/

def putUvarintLenSpec : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_put_uvarintlen.params.map (·.ty)
  retTy := convTU_fn_nghttp3_put_uvarintlen.retTy
  ghost := BitVec 64
  pre := fun g args => ⌜args = [.int .u64 g] ∧ g.toNat < 2 ^ 62⌝
  post := fun g _ rv => ⌜rv = .int .u64 (BitVec.ofNat 64 (putUvarintLen (UInt64.ofBitVec g)))⌝

theorem put_uvarintlen_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_put_uvarintlen" convTU_fn_nghttp3_put_uvarintlen putUvarintLenSpec := by
  pcm_enter
  have ⟨⟨hargs, hlt62⟩, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; injection ha1 with _ hge; subst _bv
  have hgn : (UInt64.ofBitVec _g).toNat = _g.toNat := rfl
  refine WP.of_det rfl ?_
  refine wp_if_u64_lt_i32 (by decide) rfl _hSt ?_
  by_cases h1 : _g.toNat < 64
  · simp only [h1, ↓reduceIte]
    pcm_steps
    simp [putUvarintLen, hgn, h1]; rfl
  · simp only [h1, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine wp_if_u64_lt_i32 (by decide) rfl _hSt ?_
    by_cases h2 : _g.toNat < 16384
    · simp only [h2, ↓reduceIte]
      pcm_steps
      simp [putUvarintLen, hgn, h1, h2]; rfl
    · simp only [h2, ↓reduceIte]
      refine WP.of_det rfl ?_
      refine wp_if_u64_lt_i32 (by decide) rfl _hSt ?_
      by_cases h3 : _g.toNat < 1073741824
      · simp only [h3, ↓reduceIte]
        pcm_steps
        simp [putUvarintLen, hgn, h1, h2, h3]; rfl
      · simp only [h3, ↓reduceIte]
        refine WP.of_det rfl ?_
        refine wp_if_not_u64_lt_u64_false (by decide) hlt62 rfl _hSt ?_
        pcm_steps
        simp [putUvarintLen, hgn, h1, h2, h3]; rfl

/-! ### 3.6 `nghttp3_put_uvarint` (Public API) -/

def putUvarintEncoded (n : UInt64) : List UInt8 :=
  if n.toNat < 64 then [UInt8.ofNat n.toNat]
  else if n.toNat < 16384 then
    [UInt8.ofNat (n.toNat / 256 ||| 0x40), UInt8.ofNat (n.toNat % 256)]
  else if n.toNat < 1073741824 then
    [UInt8.ofNat ((n.toNat / 2^24) % 256 ||| 0x80),
     UInt8.ofNat ((n.toNat / 2^16) % 256),
     UInt8.ofNat ((n.toNat / 2^8) % 256),
     UInt8.ofNat (n.toNat % 256)]
  else
    [UInt8.ofNat ((n.toNat / 2^56) % 256 ||| 0xC0),
     UInt8.ofNat ((n.toNat / 2^48) % 256),
     UInt8.ofNat ((n.toNat / 2^40) % 256),
     UInt8.ofNat ((n.toNat / 2^32) % 256),
     UInt8.ofNat ((n.toNat / 2^24) % 256),
     UInt8.ofNat ((n.toNat / 2^16) % 256),
     UInt8.ofNat ((n.toNat / 2^8) % 256),
     UInt8.ofNat (n.toNat % 256)]

theorem putUvarintEncoded_props (n : UInt64) (h : n.toNat < 2 ^ 62) :
    ∃ b0, (putUvarintEncoded n).head? = some b0 ∧
      (putUvarintEncoded n).length = putUvarintLen n ∧
      (putUvarintEncoded n).length = uvarintLen b0 ∧
      uvarintVal (putUvarintEncoded n) = n := by
  unfold putUvarintEncoded putUvarintLen
  by_cases h1 : n.toNat < 64
  · simp only [h1, ↓reduceIte, List.head?_cons, List.length_cons, List.length_nil]
    have ⟨hl, hv⟩ := put_uvarint_case0 n h1
    exact ⟨_, rfl, trivial, hl.symm, hv⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n.toNat < 16384
    · simp only [h2, ↓reduceIte, List.head?_cons, List.length_cons, List.length_nil]
      have ⟨hl, hv⟩ := put_uvarint_case1 n (by omega) h2
      exact ⟨_, rfl, trivial, hl.symm, hv⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : n.toNat < 1073741824
      · simp only [h3, ↓reduceIte, List.head?_cons, List.length_cons, List.length_nil]
        have ⟨hl, hv⟩ := put_uvarint_case2 n h3
        exact ⟨_, rfl, trivial, hl.symm, hv⟩
      · simp only [h3, ↓reduceIte, List.head?_cons, List.length_cons, List.length_nil]
        have ⟨hl, hv⟩ := put_uvarint_case3 n h
        exact ⟨_, rfl, trivial, hl.symm, hv⟩

def putUvarintSpec : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_put_uvarint.params.map (·.ty)
  retTy := convTU_fn_nghttp3_put_uvarint.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (bp, oP, v) := g
    let len := putUvarintLen (UInt64.ofBitVec v)
    ⌜args = [.ptr bp (Int64.ofInt (oP : Int)), .int .u64 v] ∧
      v.toNat < 2 ^ 62 ∧ oP + len < ptrDiffLimit⌝ ∗
    (pexists fun bmP => ⌜bmP.perm = .rw ∧ oP + len ≤ bmP.size⌝ ∗ BlockInfo bp bmP) ∗
    Uninit bp oP len
  post := fun g _ rv =>
    let (bp, oP, v) := g
    let len := putUvarintLen (UInt64.ofBitVec v)
    ⌜rv = .ptr bp (Int64.ofInt ((oP + len : Nat) : Int))⌝ ∗
    (pexists fun bmP => ⌜bmP.perm = .rw ∧ oP + len ≤ bmP.size⌝ ∗ BlockInfo bp bmP) ∗
    PointsToRaw bp oP Frac.full ((putUvarintEncoded (UInt64.ofBitVec v)).map MemByte.byte)

/-- Helper: execute `*p |= mask` on the head byte of `PointsToRaw bp oP Frac.full (.byte b0 :: tail)`! -/
private theorem wp_orEq_head_byte {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {bp oP : Nat} {bmP : BlockMeta} {b0 : UInt8} {tail : List MemByte}
    {mask : BitVec 32} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hrw : bmP.perm = .rw) (hhi : oP + 1 ≤ bmP.size)
    (hnomod : mods.conflicts bp (Int64.ofInt (oP : Int)) 1 = false)
    (hmaskLt : mask.toNat < 256)
    (hs : PCMSt m (BlockInfo bp bmP ∗ PointsToRaw bp oP Frac.full (.byte b0 :: tail) ∗ R) F)
    (hk : ∀ m',
      PCMSt m' (BlockInfo bp bmP ∗
        PointsToRaw bp oP Frac.full (.byte (UInt8.ofNat (b0.toNat ||| mask.toNat)) :: tail) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat 8 (b0.toNat ||| mask.toNat))) u8Ty) fs)
          ctx (⟨bp, Int64.ofInt (oP : Int), 1⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32 mask) (.int .u32))
        (.assignRhsF .orEq bp (Int64.ofInt (oP : Int)) u8Ty :: fs)) ctx mods) env blks m os k) Φ := by
  have hs1 : PCMSt m (PointsToRW prog.tags bp oP (.int .u8) (.int .u8 b0.toBitVec) ∗
      (BlockInfo bp bmP ∗ PointsToRaw bp (oP + 1) Frac.full tail ∗ R)) F := by
    refine hs.conseq ?_
    have hsp : PointsToRaw bp oP Frac.full (.byte b0 :: tail) ⊢
        PointsToRaw bp oP Frac.full [.byte b0] ∗ PointsToRaw bp (oP + 1) Frac.full tail :=
      (pointsToRaw_cons_iff bp oP Frac.full (.byte b0) tail).mp
    have h0 : BlockInfo bp bmP ∗ PointsToRaw bp oP Frac.full (.byte b0 :: tail) ∗ R ⊢
        BlockInfo bp bmP ∗ (PointsToRaw bp oP Frac.full [.byte b0] ∗ PointsToRaw bp (oP + 1) Frac.full tail) ∗ R :=
      psep_mono_right (psep_mono_left hsp)
    have h1 : BlockInfo bp bmP ∗ (PointsToRaw bp oP Frac.full [.byte b0] ∗ PointsToRaw bp (oP + 1) Frac.full tail) ∗ R ⊢
        (BlockInfo bp bmP ∗ PointsToRaw bp oP Frac.full [.byte b0]) ∗
        (BlockInfo bp bmP ∗ PointsToRaw bp (oP + 1) Frac.full tail ∗ R) := by pcm_cancel
    exact (h0.trans h1).trans (psep_mono_left (raw_byte_to_pointsToRW hrw hhi))
  have hbin : applyBinary cfg prog.tags m .bitOr (.int .u8 b0.toBitVec) u8Ty (.int .u32 mask) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (b0.toNat ||| mask.toNat)), .int .u32) := by
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    change some (Val.int .u32 (BitVec.ofInt 32 (b0.toBitVec.toNat : Int) ||| BitVec.ofInt 32 (mask.toNat : Int)), CTy.int .u32) = _
    congr 2; congr 1; apply BitVec.eq_of_toNat_eq
    have hb0lt : b0.toNat < 256 := b0.toBitVec.isLt
    have hmlt : mask.toNat < 2 ^ 32 := mask.isLt
    simp only [BitVec.toNat_or, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have e1 : ((b0.toBitVec.toNat : Int) % ↑(2 ^ 32 : Nat)).toNat = b0.toNat := by
      change ((b0.toNat : Int) % ↑(2 ^ 32 : Nat)).toNat = b0.toNat; omega
    have e2 : ((mask.toNat : Int) % ↑(2 ^ 32 : Nat)).toNat = mask.toNat := by omega
    rw [e1, e2]
    have hlt : (b0.toNat ||| mask.toNat) < 256 := Nat.or_lt_two_pow (n := 8) hb0lt hmaskLt
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hcast : castVal m u8Ty (.int .u32 (BitVec.ofNat 32 (b0.toNat ||| mask.toNat))) =
      some (.int .u8 (BitVec.ofNat 8 (b0.toNat ||| mask.toNat))) := by
    unfold castVal
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    congr 1; apply BitVec.eq_of_toNat_eq
    have hlt : (b0.toNat ||| mask.toNat) < 256 := Nat.or_lt_two_pow (n := 8) b0.toBitVec.isLt hmaskLt
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, IntKind.bits,
      Nat.mod_eq_of_lt (by omega : (b0.toNat ||| mask.toNat) < 2 ^ 32), Nat.mod_eq_of_lt hlt]
    omega
  have hsz1 : sizeofTy prog.tags u8Ty = 1 :=
    sizeofTy_scalar prog.tags (rfl : scalarKind? u8Ty = some (.int .u8))
  refine WP.assign_op_pointsToRW (bop := .bitOr) (ty := .int .u8) rfl rfl rfl rfl (by rw [hsz1]; exact hnomod) hs1 hbin hcast ?_
  intro m' hs'
  rw [hsz1]
  have hsRaw : PCMSt m' (BlockInfo bp bmP ∗
      PointsToRaw bp oP Frac.full (.byte (UInt8.ofNat (b0.toNat ||| mask.toNat)) :: tail) ∗ R) F := by
    have h2 := hs'.conseq (psep_mono_left pointsToRW_u8_to_raw)
    obtain ⟨bm2, h2⟩ := PCMSt.elim_exists_sep h2
    obtain ⟨_, h2⟩ := (h2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have hbyteEq : UInt8.ofBitVec (BitVec.ofNat 8 (b0.toNat ||| mask.toNat)) =
        UInt8.ofNat (b0.toNat ||| mask.toNat) := rfl
    rw [hbyteEq] at h2
    have hdrop : PCMSt m' ((BlockInfo bp bmP ∗
        (PointsToRaw bp oP Frac.full [.byte (UInt8.ofNat (b0.toNat ||| mask.toNat))] ∗
         PointsToRaw bp (oP + 1) Frac.full tail) ∗ R) ∗ BlockInfo bp bm2) F :=
      h2.conseq (by pcm_cancel)
    exact hdrop.drop_right.conseq (psep_mono_right (psep_mono_left (pointsToRaw_cons_iff _ _ _ _ _).mpr))
  exact hk m' hsRaw

private theorem rot_put_uvarint_varN {A B C D : PProp} :
    A ∗ ((B ∗ C ∗ pemp) ∗ D) ⊢ C ∗ (A ∗ B ∗ D) := by pcm_cancel

theorem put_uvarint_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (h16 : PCMFnValid prog cfg ext n "nghttp3_put_uint16be" putUint16beSpec)
    (h32 : PCMFnValid prog cfg ext n "nghttp3_put_uint32be" putUint32beSpec)
    (h64 : PCMFnValid prog cfg ext n "nghttp3_put_uint64be" putUint64beSpec)
    (hp16 : prog.fnProtos "nghttp3_put_uint16be" = some (.ptr u8Ty, [.ptr u8Ty, .typedef "uint16_t" (.int .u16)], false))
    (hp32 : prog.fnProtos "nghttp3_put_uint32be" = some (.ptr u8Ty, [.ptr u8Ty, .typedef "uint32_t" (.int .u32)], false))
    (hp64 : prog.fnProtos "nghttp3_put_uint64be" = some (.ptr u8Ty, [.ptr u8Ty, u64Ty], false))
    (hl16 : (prog.fnStatics "nghttp3_put_uvarint" ++ prog.globalEnv).lookup "nghttp3_put_uint16be" = none)
    (hl32 : (prog.fnStatics "nghttp3_put_uvarint" ++ prog.globalEnv).lookup "nghttp3_put_uint32be" = none)
    (hl64 : (prog.fnStatics "nghttp3_put_uvarint" ++ prog.globalEnv).lookup "nghttp3_put_uint64be" = none)
    (he16 : enumConst? prog.tags "nghttp3_put_uint16be" = none)
    (he32 : enumConst? prog.tags "nghttp3_put_uint32be" = none)
    (he64 : enumConst? prog.tags "nghttp3_put_uint64be" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_put_uvarint" convTU_fn_nghttp3_put_uvarint putUvarintSpec := by
  pcm_enter
  rcases _g with ⟨bp, oP, v⟩
  have ⟨⟨hargs, hlt62, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  injection ha2 with _ ha2'; subst ha1 _bv
  have hvn : (UInt64.ofBitVec v).toNat = v.toNat := rfl
  -- Step `.block`, `uint8_t *rv;` declaration, and land directly on `if (n < 64)`!
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  pcm_step
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine wp_if_u64_lt_i32 (by decide) rfl (_hSt.conseq rot_put_uvarint_varN) ?_
  by_cases h1 : v.toNat < 64
  · simp only [h1, ↓reduceIte]
    have hlen1 : putUvarintLen (UInt64.ofBitVec v) = 1 := by simp [putUvarintLen, hvn, h1]
    have henc1 : putUvarintEncoded (UInt64.ofBitVec v) = [UInt8.ofNat v.toNat] := by
      simp [putUvarintEncoded, hvn, h1]
    rw [hlen1] at hlim _hSt
    have _hStP := _hSt.conseq rot_put_uvarint_case0_live
    obtain ⟨bmP, _hStP⟩ := PCMSt.elim_exists_sep _hStP
    obtain ⟨⟨hrwP, hszP⟩, _hStP⟩ := (_hStP.conseq (psep_assoc _ _ _).mp).elim_pure_left
    pcm_steps
    have hliveP : ∃ blkP, _mLocal.blocks bp = some blkP ∧ BlockMeta.ofBlock blkP = bmP := by
      have hU : PCMSt _mLocal (BlockInfo bp bmP ∗ Uninit bp oP 1) _F :=
        (_hStP.conseq rot_put_uvarint_case0_uninit).drop_right
      obtain ⟨bs0, hU⟩ := PCMSt.elim_exists_sep (hU.conseq (psep_comm _ _).mp)
      obtain ⟨hl0, hU⟩ := (hU.conseq (psep_assoc _ _ _).mp).elim_pure_left
      have hrb := PCMSt.readBytes (hs := hU) (by omega)
      unfold Mem.readBytes at hrb
      cases hmb : _mLocal.blocks bp with
      | none => rw [hmb] at hrb; cases hrb
      | some blkP => exact ⟨blkP, rfl, pcmSt_blockInfo_meta hU.drop_left hmb⟩
    have hsz1 : sizeofTy prog.tags u8Ty = 1 :=
      sizeofTy_scalar prog.tags (rfl : scalarKind? u8Ty = some (.int .u8))
    refine WP.incDec_ptr_byte (op := .postInc) (b := bp) (o := oP) (bm := bmP) (el := u8Ty)
      (Or.inr rfl) rfl rfl hsz1 rfl hszP hliveP (_hStP.conseq rot_put_uvarint_case0_inc) ?_
    intro m1 _hSt1
    have hneBN := stackSlot_ne_stackSlot (_hSt1.conseq rot_case1_slots)
    have hneBP := stackSlot_ptr_ne_uninit1 hszP _hSt1
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.read_var_stackSlot rfl rfl rfl (by simp [ModSet.conflicts, hneBN]) (_hSt1.conseq rot_case1_varN) (fun _ => ?_)
    have hcastU8 : castVal m1 u8Ty (.int .u64 v) = some (.int .u8 (BitVec.ofInt 8 (v.toNat : Int))) := by
      unfold castVal u8Ty
      simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    refine WP.cast_pcm hcastU8 ?_
    have hAny1 : BlockInfo bp bmP ∗ Uninit bp oP 1 ⊢ PointsToAny prog.tags bp oP (.int .u8) := by
      unfold PointsToAny
      rw [sizeofTy_scalar prog.tags (rfl : scalarKind? (.int .u8) = some (.int .u8)),
          alignofTy_scalar prog.tags (rfl : scalarKind? (.int .u8) = some (.int .u8))]
      exact pexists_intro bmP (psep_pure_intro_left ⟨hrwP, Nat.mod_one _, hszP⟩ (Entails.refl _))
    have _hSt1' := (_hSt1.conseq rot_put_uvarint_case0_any').conseq (psep_mono_left hAny1)
    have hcastU8' : castVal m1 u8Ty (.int .u8 (BitVec.ofInt 8 (v.toNat : Int))) =
        some (.int .u8 (BitVec.ofNat 8 v.toNat)) := by
      unfold castVal u8Ty
      simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, IntKind.bits]; omega
    refine WP.assign_pointsToAny (ty := .int .u8) rfl rfl rfl (by simp [ModSet.conflicts, hneBP]) hcastU8' _hSt1' ?_
    intro m2 _hSt2
    have _hSt2' := _hSt2.conseq (psep_mono_left pointsToRW_u8_to_raw)
    obtain ⟨bmP', _hSt2'⟩ := PCMSt.elim_exists_sep _hSt2'
    obtain ⟨_, _hSt2'⟩ := (_hSt2'.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have hbyteEq : UInt8.ofBitVec (BitVec.ofNat 8 v.toNat) = UInt8.ofNat v.toNat := rfl
    rw [hbyteEq] at _hSt2'
    have _hSt2'' := (_hSt2'.conseq rot_put_uvarint_case0_drop).drop_right
    dsimp only at hk
    rw [hlen1, henc1] at hk
    pcm_steps
    exact psep_mono_left (pexists_intro bmP (psep_pure_intro_left ⟨hrwP, hszP⟩ (Entails.refl _)))
  · simp only [h1, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine wp_if_u64_lt_i32 (by decide) rfl (_hSt.conseq rot_put_uvarint_varN) ?_
    by_cases h2 : v.toNat < 16384
    · simp only [h2, ↓reduceIte]
      have hlen2 : putUvarintLen (UInt64.ofBitVec v) = 2 := by simp [putUvarintLen, hvn, h1, h2]
      have henc2 : putUvarintEncoded (UInt64.ofBitVec v) =
          [UInt8.ofNat (v.toNat / 256 ||| 0x40), UInt8.ofNat (v.toNat % 256)] := by
        simp [putUvarintEncoded, hvn, h1, h2]
      rw [hlen2] at hlim _hSt
      pcm_steps
      let v16 : BitVec 16 := BitVec.ofInt 16 (v.toNat : Int)
      have hv16 : v16.toNat = v.toNat := by simp [v16]; omega
      have hco16 : coerceCallArgs _mLocal putUint16beSpec.paramTys putUint16beSpec.variadic
          (([] ++ [(.ptr bp (Int64.ofInt (oP : Int)), (CTy.typedef "uint8_t" (.int .u8)).ptr.decay)]) ++
            [(.int .u16 v16, (CTy.typedef "uint16_t" (.int .u16)).decay)]) =
          some [.ptr bp (Int64.ofInt (oP : Int)), .int .u16 v16] := by
        simp [putUint16beSpec, convTU_fn_nghttp3_put_uint16be, coerceCallArgs, castVal, CTy.decay,
          CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
        congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, IntKind.bits, hv16]; omega
      refine WP.call_args_pcm (S := putUint16beSpec) (bp, oP, v16) h16 rfl hco16
        (_hSt.conseq ((psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)).trans prep_put_be)) trivial ?_
      intro rv m1 os1 _hStPost _
      dsimp only [putUint16beSpec] at _hStPost
      obtain ⟨hrv, _hSt1⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
      have _hStP := _hSt1.conseq rot_put_uvarint_orEq_ex
      obtain ⟨bmP, _hStP⟩ := PCMSt.elim_exists_sep _hStP
      obtain ⟨⟨hrwP, hszP⟩, _hStP⟩ := (_hStP.conseq (psep_assoc _ _ _).mp).elim_pure_left
      simp only [be16Bytes, hv16, List.map] at _hStP
      pcm_steps
      refine wp_orEq_head_byte hrwP (by omega) rfl (by decide) (_hSt.conseq rot_put_uvarint_orEq_after) ?_
      intro m2 _hSt2
      have hb0eq : (UInt8.ofNat (v.toNat / 256)).toNat = v.toNat / 256 := by
        rw [uint8_ofNat_toNat]; omega
      dsimp only [IntKind.bits] at _hSt2
      rw [hb0eq, show (BitVec.ofInt 32 0x40).toNat = 0x40 from rfl] at _hSt2
      dsimp only at hk
      rw [hlen2, henc2] at hk
      pcm_steps
      exact psep_mono_left (pexists_intro bmP (psep_pure_intro_left ⟨hrwP, hszP⟩ (Entails.refl _)))
    · simp only [h2, ↓reduceIte]
      refine WP.of_det rfl ?_
      refine wp_if_u64_lt_i32 (by decide) rfl (_hSt.conseq rot_put_uvarint_varN) ?_
      by_cases h3 : v.toNat < 1073741824
      · simp only [h3, ↓reduceIte]
        have hlen4 : putUvarintLen (UInt64.ofBitVec v) = 4 := by simp [putUvarintLen, hvn, h1, h2, h3]
        have henc4 : putUvarintEncoded (UInt64.ofBitVec v) =
            [UInt8.ofNat ((v.toNat / 2^24) % 256 ||| 0x80),
             UInt8.ofNat ((v.toNat / 2^16) % 256),
             UInt8.ofNat ((v.toNat / 2^8) % 256),
             UInt8.ofNat (v.toNat % 256)] := by
          simp [putUvarintEncoded, hvn, h1, h2, h3]
        rw [hlen4] at hlim _hSt
        pcm_steps
        let v32 : BitVec 32 := BitVec.ofInt 32 (v.toNat : Int)
        have hv32 : v32.toNat = v.toNat := by simp [v32]; omega
        have hco32 : coerceCallArgs _mLocal putUint32beSpec.paramTys putUint32beSpec.variadic
            (([] ++ [(.ptr bp (Int64.ofInt (oP : Int)), (CTy.typedef "uint8_t" (.int .u8)).ptr.decay)]) ++
              [(.int .u32 v32, (CTy.typedef "uint32_t" (.int .u32)).decay)]) =
            some [.ptr bp (Int64.ofInt (oP : Int)), .int .u32 v32] := by
          simp [putUint32beSpec, convTU_fn_nghttp3_put_uint32be, coerceCallArgs, castVal, CTy.decay,
            CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
          congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, IntKind.bits, hv32]; omega
        refine WP.call_args_pcm (S := putUint32beSpec) (bp, oP, v32) h32 rfl hco32
          (_hSt.conseq ((psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)).trans prep_put_be)) trivial ?_
        intro rv m1 os1 _hStPost _
        dsimp only [putUint32beSpec] at _hStPost
        obtain ⟨hrv, _hSt1⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
        have _hStP := _hSt1.conseq rot_put_uvarint_orEq_ex
        obtain ⟨bmP, _hStP⟩ := PCMSt.elim_exists_sep _hStP
        obtain ⟨⟨hrwP, hszP⟩, _hStP⟩ := (_hStP.conseq (psep_assoc _ _ _).mp).elim_pure_left
        simp only [be32Bytes, hv32, List.map] at _hStP
        pcm_steps
        refine wp_orEq_head_byte hrwP (by omega) rfl (by decide) (_hSt.conseq rot_put_uvarint_orEq_after) ?_
        intro m2 _hSt2
        have hb0eq : (UInt8.ofNat ((v.toNat / 16777216) % 256)).toNat = (v.toNat / 2^24) % 256 := by
          rw [uint8_ofNat_toNat]; omega
        dsimp only [IntKind.bits] at _hSt2
        rw [hb0eq, show (BitVec.ofInt 32 0x80).toNat = 0x80 from rfl] at _hSt2
        dsimp only at hk
        rw [hlen4, henc4] at hk
        pcm_steps
        exact psep_mono_left (pexists_intro bmP (psep_pure_intro_left ⟨hrwP, hszP⟩ (Entails.refl _)))
      · simp only [h3, ↓reduceIte]
        have hlen8 : putUvarintLen (UInt64.ofBitVec v) = 8 := by simp [putUvarintLen, hvn, h1, h2, h3]
        have henc8 : putUvarintEncoded (UInt64.ofBitVec v) =
            [UInt8.ofNat ((v.toNat / 2^56) % 256 ||| 0xC0),
             UInt8.ofNat ((v.toNat / 2^48) % 256),
             UInt8.ofNat ((v.toNat / 2^40) % 256),
             UInt8.ofNat ((v.toNat / 2^32) % 256),
             UInt8.ofNat ((v.toNat / 2^24) % 256),
             UInt8.ofNat ((v.toNat / 2^16) % 256),
             UInt8.ofNat ((v.toNat / 2^8) % 256),
             UInt8.ofNat (v.toNat % 256)] := by
          simp [putUvarintEncoded, hvn, h1, h2, h3]
        rw [hlen8] at hlim _hSt
        refine WP.of_det rfl ?_
        refine wp_if_not_u64_lt_u64_false (by decide) hlt62 rfl (_hSt.conseq rot_put_uvarint_varN) ?_
        pcm_steps
        have hco64 : coerceCallArgs _mLocal putUint64beSpec.paramTys putUint64beSpec.variadic
            (([] ++ [(.ptr bp (Int64.ofInt (oP : Int)), (CTy.typedef "uint8_t" (.int .u8)).ptr.decay)]) ++
              [(.int .u64 v, (CTy.typedef "uint64_t" (.int .u64)).decay)]) =
            some [.ptr bp (Int64.ofInt (oP : Int)), .int .u64 v] := by
          simp [putUint64beSpec, convTU_fn_nghttp3_put_uint64be, coerceCallArgs, castVal, CTy.decay,
            CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
          congr 1; apply BitVec.eq_of_toNat_eq; have hlt64 : v.toNat < 2 ^ 64 := v.isLt
          simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hlt64]
        refine WP.call_args_pcm (S := putUint64beSpec) (bp, oP, v) h64 rfl hco64
          (_hSt.conseq ((psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)).trans prep_put_be)) trivial ?_
        intro rv m1 os1 _hStPost _
        dsimp only [putUint64beSpec] at _hStPost
        obtain ⟨hrv, _hSt1⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
        have _hStP := _hSt1.conseq rot_put_uvarint_orEq_ex
        obtain ⟨bmP, _hStP⟩ := PCMSt.elim_exists_sep _hStP
        obtain ⟨⟨hrwP, hszP⟩, _hStP⟩ := (_hStP.conseq (psep_assoc _ _ _).mp).elim_pure_left
        simp only [be64Bytes, List.map] at _hStP
        pcm_steps
        refine wp_orEq_head_byte hrwP (by omega) rfl (by decide) (_hSt.conseq rot_put_uvarint_orEq_after) ?_
        intro m2 _hSt2
        have hb0eq : (UInt8.ofNat ((v.toNat / 2^56) % 256)).toNat = (v.toNat / 2^56) % 256 := by
          rw [uint8_ofNat_toNat]; omega
        dsimp only [IntKind.bits] at _hSt2
        rw [hb0eq, show (BitVec.ofInt 32 0xC0).toNat = 0xC0 from rfl] at _hSt2
        dsimp only at hk
        rw [hlen8, henc8] at hk
        pcm_steps
        exact psep_mono_left (pexists_intro bmP (psep_pure_intro_left ⟨hrwP, hszP⟩ (Entails.refl _)))

end Nghttp3.Proof.Conv
