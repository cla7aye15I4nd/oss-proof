import Zlib.Proof.Gzlib.Core

/-! # `gz_reset`, Shared `GzFile` Combinators, & `gzrewind` (`Zlib.Proof.GzlibSeekBase`)
Proves `gz_reset` (`FrozenCallSpec`), shared `GzFilePre`/`Mut` + `gzStateInv_of_gz_mut`,
and `gzrewind` (`FrozenCallSpec`). -/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

theorem promoteVariadicArg_i32 (v : BitVec 32) : promoteVariadicArg (.int .i32 v) = .int .i32 v := rfl
theorem promoteVariadicArg_ptr (b : BlockId) (o : Int64) : promoteVariadicArg (.ptr b o) = .ptr b o := rfl
theorem ite_signed_i32 {α : Sort _} (a b : α) : (if IntKind.i32.signed = true then a else b) = a := rfl
theorem ite_signed_i64 {α : Sort _} (a b : α) : (if IntKind.i64.signed = true then a else b) = a := rfl
theorem ite_signed_u32 {α : Sort _} (a b : α) : (if IntKind.u32.signed = true then a else b) = b := rfl
theorem ite_signed_u64 {α : Sort _} (a b : α) : (if IntKind.u64.signed = true then a else b) = b := rfl

macro "gz_ext_args" : tactic => `(tactic| (
  try dsimp only [CallSpec.of_ext, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
    List.length, List.take, List.drop, List.zip, List.zipWith, List.map, List.reverse, List.reverseAux, List.append,
    Zlib.Proof.GzlibCore.usualArith_i8_i32, Zlib.Proof.GzlibCore.usualArith_i32_i8, Zlib.Proof.GzlibCore.usualArith_u8_i32, Zlib.Proof.GzlibCore.usualArith_i32_u8,
    Zlib.Proof.GzlibCore.usualArith_i32_i32, Zlib.Proof.GzlibCore.usualArith_u32_u32, Zlib.Proof.GzlibCore.usualArith_i32_u32, Zlib.Proof.GzlibCore.usualArith_u32_i32,
    Zlib.Proof.GzlibCore.usualArith_i64_i32, Zlib.Proof.GzlibCore.usualArith_i32_i64, Zlib.Proof.GzlibCore.usualArith_i64_u32, Zlib.Proof.GzlibCore.usualArith_u32_i64,
    Zlib.Proof.GzlibCore.usualArith_i64_i64, Zlib.Proof.GzlibCore.usualArith_i64_u64, Zlib.Proof.GzlibCore.usualArith_u64_i64,
    Zlib.Proof.GzlibCore.usualArith_u64_i32, Zlib.Proof.GzlibCore.usualArith_i32_u64, Zlib.Proof.GzlibCore.usualArith_u64_u32, Zlib.Proof.GzlibCore.usualArith_u32_u64, Zlib.Proof.GzlibCore.usualArith_u64_u64,
    Sem.ofIntCast, IntKind.bits, bind, Option.bind, pure, Pure.pure]
  try dsimp only [promoteVariadicArg_i32, promoteVariadicArg_ptr,
    ite_signed_i32, ite_signed_i64, ite_signed_u32, ite_signed_u64,
    Zlib.Proof.GzlibCore.valIntNum_i8, Zlib.Proof.GzlibCore.valIntNum_u8, Zlib.Proof.GzlibCore.valIntNum_i16, Zlib.Proof.GzlibCore.valIntNum_u16,
    Zlib.Proof.GzlibCore.valIntNum_i32, Zlib.Proof.GzlibCore.valIntNum_u32, Zlib.Proof.GzlibCore.valIntNum_i64, Zlib.Proof.GzlibCore.valIntNum_u64, ↓reduceIte]
  repeat (first
    | rw [List.reverse_cons]
    | rw [List.reverse_nil]
    | rw [List.nil_append]
    | rw [List.cons_append]
    | rw [BitVec.ofInt_toInt]
    | rw [BitVec.ofInt_natCast]
    | rw [BitVec.ofNat_toNat]
    | rw [BitVec.setWidth_eq])
  rfl))

theorem vcReturn_i32_to_i64 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .i64 := by rfl) {v : BitVec 32}
    {onVoid : Prop} {K : Val → CTy → Prop} (hk : K (.int .i64 (BitVec.ofInt 64 v.toInt)) ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.int .i32 v) K) :=
  vcReturn_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte] using hk)

theorem vcCast_u32_to_i64 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .i64 := by rfl) {v : BitVec 32}
    {K : Val → CTy → Prop} (hk : K (.int .i64 (BitVec.ofInt 64 (v.toNat : Int))) ty) : vcCast m ty (.int .u32 v) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte] using hk)

theorem vcBinary_i64_i32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .i64 := by rfl) (ht2 : t2.intKind? = some .i32 := by rfl)
    {a : BitVec 64} {b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i64 a) t1 (.int .i32 b) t2 K := by
  have hua : IntKind.i64.usualArith IntKind.i32 = .i64 := rfl
  have hb64 : (BitVec.ofInt 64 b.toInt).toInt = b.toInt := by
    have := BitVec.le_toInt b; have := @BitVec.toInt_lt 32 b; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
     simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt, hb64]; exact ⟨trivial, hk⟩)

theorem vcBinary_i64_i32_addsub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp} (hop : op = .add ∨ op = .sub)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .i64 := by rfl) (ht2 : t2.intKind? = some .i32 := by rfl)
    {a : BitVec 64} {b : BitVec 32}
    (hin : IntKind.i64.inRange (if op = .add then a.toInt + b.toInt else a.toInt - b.toInt) = true) {K : Val → CTy → Prop}
    (hk : K (.int .i64 (if op = .add then a + BitVec.ofInt 64 b.toInt else a - BitVec.ofInt 64 b.toInt)) (.int .i64)) :
    vcBinary cfg tags m op (.int .i64 a) t1 (.int .i32 b) t2 K := by
  have hua : IntKind.i64.usualArith IntKind.i32 = .i64 := rfl
  have hb64 : (BitVec.ofInt 64 b.toInt).toInt = b.toInt := by
    have := BitVec.le_toInt b; have := @BitVec.toInt_lt 32 b; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  rcases hop with rfl | rfl
  · simp only [↓reduceIte] at hin hk
    unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt, hb64]; exact ⟨fun _ => hin, hk⟩
  · simp only [reduceCtorEq, ↓reduceIte] at hin hk
    unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt, hb64]; exact ⟨fun _ => hin, hk⟩

theorem vcBinary_i64_u32_addsub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp} (hop : op = .add ∨ op = .sub)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .i64 := by rfl) (ht2 : t2.intKind? = some .u32 := by rfl)
    {a : BitVec 64} {b : BitVec 32}
    (hin : IntKind.i64.inRange (if op = .add then a.toInt + (b.toNat : Int) else a.toInt - (b.toNat : Int)) = true) {K : Val → CTy → Prop}
    (hk : K (.int .i64 (if op = .add then a + BitVec.ofInt 64 (b.toNat : Int) else a - BitVec.ofInt 64 (b.toNat : Int))) (.int .i64)) :
    vcBinary cfg tags m op (.int .i64 a) t1 (.int .u32 b) t2 K := by
  have hua : IntKind.i64.usualArith IntKind.u32 = .i64 := rfl
  have hb64 : (BitVec.ofInt 64 (b.toNat : Int)).toInt = (b.toNat : Int) := by
    have := b.isLt; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  rcases hop with rfl | rfl
  · simp only [↓reduceIte] at hin hk
    unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_toInt, hb64]; exact ⟨fun _ => hin, hk⟩
  · simp only [reduceCtorEq, ↓reduceIte] at hin hk
    unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_toInt, hb64]; exact ⟨fun _ => hin, hk⟩

/-! ## 1. `gz_reset` (`vcFn` + `FrozenCallSpec`) -/

private def gzResetAnn : AnnStmt := annotateCStmt {} gzlibTU_fn_gz_reset.body

private abbrev gzResetPreErrRanges (gzBid : BlockId) : List (BlockId × Nat × Nat) :=
  [(gzBid, 0, 4), (gzBid, 68, 80), (gzBid, 88, 96), (gzBid, 104, 108), (gzBid, 112, 120)]

private abbrev gzResetMutRanges (gzBid : BlockId) : List (BlockId × Nat × Nat) :=
  [(gzBid, 0, 4), (gzBid, 16, 24), (gzBid, 68, 80), (gzBid, 88, 96), (gzBid, 104, 108), (gzBid, 112, 136), (gzBid, 144, 148)]

theorem gw_nodup_clear_msg {gw : GzWitness} (hnd : gw.ownedList.Nodup) :
    ({ gw with msg? := none } : GzWitness).ownedList.Nodup := by
  dsimp only [GzWitness.ownedList] at hnd ⊢
  cases hm : gw.msg? with
  | none => simpa [hm] using hnd
  | some mb =>
    simp only [hm, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append] at hnd ⊢
    rcases List.nodup_cons.mp hnd with ⟨h1, hnd1⟩
    rcases List.nodup_cons.mp hnd1 with ⟨h2, hnd2⟩
    rcases List.nodup_cons.mp hnd2 with ⟨_, hnd3⟩
    exact List.nodup_cons.mpr ⟨fun h => h1 ((List.mem_cons.mp h).elim (fun heq => heq ▸ .head _) (fun ht => .tail _ (.tail _ ht))),
      List.nodup_cons.mpr ⟨fun h => h2 (List.mem_cons_of_mem _ h), hnd3⟩⟩

theorem gw_owned_other_ne {gw : GzWitness} (hnd : gw.ownedList.Nodup) {b : BlockId}
    (hb : b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream?) :
    b ∈ gw.ownedList ∧ b ≠ gw.gzBid ∧ ¬ (gw.msg? = some b) := by
  dsimp only [GzWitness.ownedList] at hnd ⊢
  have htail : b ∈ gw.pathBid :: gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    rcases hb with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  refine ⟨List.mem_cons_of_mem _ htail, fun heq => ?_, fun hmb => ?_⟩
  · subst heq; rw [List.cons_append, List.cons_append, List.cons_append, List.nodup_cons] at hnd
    exact hnd.1 htail
  · rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append, List.nil_append, List.nodup_cons] at hnd
    apply hnd.2.2.1; simp only [List.mem_append] at hb ⊢
    rcases hb with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

noncomputable def _root_.Zlib.Proof.FrozenCallSpec.weakenPost {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop} {Post1 Post2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (f : FrozenCallSpec prog cfg ext fn Pre Post1)
    (himp : ∀ m os args rv m' os', Pre m os args → Post1 m os args rv m' os' → Post2 m os args rv m' os')
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) → (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) → (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      Pre m_clean os args → Post2 m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧ (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) → (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) → (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      Pre m_clean os args → Post2 m os args rv m_after os' → Post2 m_clean os args rv (dropBlks m_after bs) os') :
    FrozenCallSpec prog cfg ext fn Pre Post2 :=
  { spec := {
      sym := f.spec.sym, paramTys := f.spec.paramTys, retTy := f.spec.retTy, variadic := f.spec.variadic, pre := Pre, post := Post2,
      pre_mono := fun bs h1 h2 h3 h4 h5 hpre => by rw [← f.pre_eq]; exact f.spec.pre_mono bs h1 h2 h3 h4 h5 (by rw [f.pre_eq]; exact hpre),
      post_stack := hpost_stack, post_drop := hpost_drop,
      sound := fun hd hs hp hco hpre hcont => f.spec.sound hd hs hp hco (by rw [f.pre_eq]; exact hpre)
        fun rv m' os' hpo => hcont rv m' os' (himp _ _ _ _ _ _ hpre (by rw [← f.post_eq]; exact hpo)),
      sound_safe := fun hd hs hp hco hpre hcont => f.spec.sound_safe hd hs hp hco (by rw [f.pre_eq]; exact hpre)
        fun rv m' os' hpo => hcont rv m' os' (himp _ _ _ _ _ _ hpre (by rw [← f.post_eq]; exact hpo)) },
    sym_eq := f.sym_eq, paramTys_eq := f.paramTys_eq, retTy_eq := f.retTy_eq, variadic_eq := f.variadic_eq, pre_eq := rfl, post_eq := rfl }

def GzMsgMatch (tags : TypeEnv) (m : Mem) (gw : GzWitness) : Prop :=
  match gw.msg? with
  | none => readField? tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some .null ∨ readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "err" = some (-4)
  | some mb => readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "err" ≠ some (-4) ∧ readField? tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0)

theorem gzWitness_unique_of_mem {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw1 gw2 : GzWitness} (hgz : gw1.gzBid = gw2.gzBid)
    (hp1 : readField? tags m (.ptr gw1.gzBid 0) "gz_state" "path" = some (.ptr gw1.pathBid 0)) (hp2 : readField? tags m (.ptr gw2.gzBid 0) "gz_state" "path" = some (.ptr gw2.pathBid 0))
    (hm1 : GzMsgMatch tags m gw1) (hm2 : GzMsgMatch tags m gw2)
    (hsz0_1 : readNatField? tags m (.ptr gw1.gzBid 0) "gz_state" "size" = some 0 → gw1.in? = none ∧ gw1.out? = none ∧ gw1.stream? = none)
    (hsz0_2 : readNatField? tags m (.ptr gw2.gzBid 0) "gz_state" "size" = some 0 → gw2.in? = none ∧ gw2.out? = none ∧ gw2.stream? = none)
    (hszp_1 : ∀ sz, readNatField? tags m (.ptr gw1.gzBid 0) "gz_state" "size" = some sz → sz > 0 → GzStateInv tags gEnv m gw1)
    (hszp_2 : ∀ sz, readNatField? tags m (.ptr gw2.gzBid 0) "gz_state" "size" = some sz → sz > 0 → GzStateInv tags gEnv m gw2)
    (hsz_some : ∃ sz, readNatField? tags m (.ptr gw1.gzBid 0) "gz_state" "size" = some sz) : gw1 = gw2 := by
  cases gw1 with | mk g1 p1 m1 i1 o1 s1 => cases gw2 with | mk g2 p2 m2 i2 o2 s2 =>
  dsimp only [GzMsgMatch] at hgz hp1 hp2 hm1 hm2 hsz0_1 hsz0_2 hszp_1 hszp_2 hsz_some; subst hgz
  rw [hp1] at hp2; injection hp2 with hpeq; injection hpeq with hp_eq; subst hp_eq
  have hm_eq : m1 = m2 := by
    cases m1 <;> cases m2
    · rfl
    · exact hm1.elim (fun h => by rw [h] at hm2; cases hm2.2) (fun h => False.elim (hm2.1 h))
    · exact hm2.elim (fun h => by rw [h] at hm1; cases hm1.2) (fun h => False.elim (hm1.1 h))
    · rw [hm1.2] at hm2; injection hm2.2 with hme; injection hme with hmb; rw [hmb]
  subst hm_eq; obtain ⟨sz, hsz⟩ := hsz_some
  rcases Nat.eq_zero_or_pos sz with rfl | hpos
  · obtain ⟨hi1, ho1, hs1⟩ := hsz0_1 hsz; obtain ⟨hi2, ho2, hs2⟩ := hsz0_2 hsz; rw [hi1, ho1, hs1, hi2, ho2, hs2]
  · have hi1 := hszp_1 sz hsz hpos; have hi2 := hszp_2 sz hsz hpos
    rcases hi1.2.2.2.2 with ⟨md1, _, sz1, _, d1, _, _, _, _, _, _, _, _, hmd1, _, hsz1, _, hd1, _, _, _, _, _, _, _, _, hmd_or1, _, _, _, _, _, _, _, _, _, _, _, _, hread1, hwrite1⟩
    rcases hi2.2.2.2.2 with ⟨md2, _, sz2, _, d2, _, _, _, _, _, _, _, _, hmd2, _, hsz2, _, hd2, _, _, _, _, _, _, _, _, hmd_or2, _, _, _, _, _, _, _, _, _, _, _, _, hread2, hwrite2⟩
    rw [hsz] at hsz1 hsz2; cases hsz1; cases hsz2; rw [hmd1] at hmd2; cases hmd2; rw [hd1] at hd2; cases hd2
    rcases hmd_or1 with rfl | rfl
    · obtain ⟨_, _, _, iw1, _, _, hi1w, ho1w, hs1w, _, _, _, _, _, hin1, _, _, _, _, _, hout1, hinf1, _⟩ := hread1 ⟨hpos, rfl⟩
      obtain ⟨_, _, _, iw2, _, _, hi2w, ho2w, hs2w, _, _, _, _, _, hin2, _, _, _, _, _, hout2, hinf2, _⟩ := hread2 ⟨hpos, rfl⟩
      dsimp only at hi1w ho1w hs1w hi2w ho2w hs2w
      rw [hin1] at hin2; cases hin2; rw [hout1] at hout2; cases hout2
      have hiw_eq : iw1 = iw2 := by
        cases iw1 with | mk st1 w1 => cases iw2 with | mk st2 w2 =>
        have hst1 := hinf1.2.2.1; have hst2 := hinf2.2.2.1; rw [hst1] at hst2; cases hst2
        have hw_eq : w1 = w2 := by
          rcases hinf1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1w⟩, _⟩
          rcases hinf2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2w⟩, _⟩
          cases w1 <;> cases w2
          · rfl
          · rw [hm1w.1] at hm2w; cases hm2w.2.2.1
          · rw [hm2w.1] at hm1w; cases hm1w.2.2.1
          · rw [hm1w.2.2.1] at hm2w; cases hm2w.2.2.1; rfl
        rw [hw_eq]
      rw [hi1w, ho1w, hs1w, hi2w, ho2w, hs2w, hiw_eq]
    · obtain ⟨hd_or, _, _, _, hi1w, _, _, _, _, _, hin1, _, hd1_1, hd0_1⟩ := hwrite1 ⟨hpos, rfl⟩
      obtain ⟨_, _, _, _, hi2w, _, _, _, _, _, hin2, _, hd1_2, hd0_2⟩ := hwrite2 ⟨hpos, rfl⟩
      dsimp only at hi1w hi2w; rw [hin1] at hin2; cases hin2
      rcases hd_or with rfl | rfl
      · obtain ⟨_, dw1, _, _, _, _, ho1w, hs1w, _, _, _, _, _, hout1, hdef1, _⟩ := hd0_1 rfl
        obtain ⟨_, dw2, _, _, _, _, ho2w, hs2w, _, _, _, _, _, hout2, hdef2, _⟩ := hd0_2 rfl
        dsimp only at ho1w hs1w ho2w hs2w; rw [hout1] at hout2; cases hout2
        have hdw_eq : dw1 = dw2 := by
          cases dw1 with | mk st1 w1 p1 hd1 pb1 => cases dw2 with | mk st2 w2 p2 hd2 pb2 =>
          rcases hdef1.1 with ⟨_, _, hst1, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw1, _, hp1d, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh1, _⟩, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb1, _⟩, _⟩
          rcases hdef2.1 with ⟨_, _, hst2, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw2, _, hp2d, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh2, _⟩, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb2, _⟩, _⟩
          rw [hst1] at hst2; cases hst2; rw [hw1] at hw2; cases hw2; rw [hp1d] at hp2d; cases hp2d; rw [hh1] at hh2; cases hh2; rw [hpb1] at hpb2; cases hpb2; rfl
        rw [hi1w, ho1w, hs1w, hi2w, ho2w, hs2w, hdw_eq]
      · obtain ⟨ho1w, hs1w⟩ := hd1_1 rfl; obtain ⟨ho2w, hs2w⟩ := hd1_2 rfl
        dsimp only at ho1w hs1w ho2w hs2w; rw [hi1w, ho1w, hs1w, hi2w, ho2w, hs2w]

def GzResetCorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzResetPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gw : GzWitness, args = [.ptr gw.gzBid 0] →
    readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) → GzMsgMatch prog.tags m gw →
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 → gw.in? = none ∧ gw.out? = none ∧ gw.stream? = none) →
    (∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz > 0 → GzStateInv prog.tags gEnv m gw) →
    GzStateInv prog.tags gEnv m' { gw with msg? := none } ∧ OSLocalEffect m m' os os' [] (fun b => b = gw.gzBid) (fun _ => False) (fun b => gw.msg? = some b) ∧
    readIntField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "pos" = some 0 ∧ readNatField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 ∧
    readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 ∧ readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "past" = some 0 ∧
    (GzStrmMsgSafe prog.tags m os gw.gzBid → GzStrmMsgSafe prog.tags m' os' gw.gzBid) ∧
    (GzRest prog.tags m gw.gzBid → GzRest prog.tags m' gw.gzBid)

set_option maxHeartbeats 600000 in
theorem gz_reset_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let specs := SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) (gz_errorCoreSpec h userExt).spec
    vcFn prog zlibPointerConfig specs gzlibTU_fn_gz_reset gzResetAnn (GzResetPre prog gEnv m0 os0) (GzResetCorePost prog gEnv m0 os0) := by
  intro specs; rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, _, gw, rfl, rfl, hgz_blk, hnd, hfresh,
    ⟨mode, size, want, fd_v, direct, level, strat, hmode_f, hsize_f, hwant_f, hfd_f, hdir_f, hlev_f, hstr_f,
      hmode_or, hwant_lo, hwant_hi, hsize_or, hdir_r, hdir_w, hstart_r⟩,
    hpath_f, ⟨pblk, hpb_m, hpk_m, hpp_m, plen, hplen_m⟩, ⟨curErr, hcurErr_f, hmsg_match⟩, hsz0_pre, hszp_pre⟩
  have hok_g := gzStateLayoutOK_of_init h; have hok_x := gzFileLayoutOK_of_init h; have hok_z := zStreamLayoutOK_of_init h
  obtain ⟨gzBlk0, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ := hgz_blk
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hmb_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmb => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
    rcases List.nodup_cons.mp hnd with ⟨h1, hnd1⟩; rcases List.nodup_cons.mp hnd1 with ⟨h2, _⟩
    exact ⟨fun heq => h1 (by simp [heq]), fun heq => h2 (by simp [heq])⟩
  have hgz_not_msg : ¬ (gw.msg? = some gw.gzBid) := fun hm => (hmb_ne gw.gzBid hm).1 rfl
  obtain ⟨hle31, hlt31, hmode_rv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hmode_f
  have hsat0 : StructAt prog.tags m gw.gzBid 0 gzStateSchema true (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))) :=
    (gzState_to_structAt_empty h ⟨gzBlk0, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ hpath_f).withField (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _) hmode_rv
  have hsx0 : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty := by simpa using gzState_x_member hsat0 hok_x
  have heff0 : OSLocalEffect m m os os (gzResetPreErrRanges gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.refl_mr m os (gzResetPreErrRanges gw.gzBid)
  dsimp only [gzlibTU_fn_gz_reset, gzResetAnn, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h; rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  gz_steps h; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) ?_
  gz_steps h; refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m, os := os }) hsx0 (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  apply vcCast_i32_to_u32; refine ⟨vst_int _, fun m1 _ hsx1 hmut1 => ?_⟩
  have hsat1 : StructAt prog.tags m1 gw.gzBid 0 gzStateSchema true (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))) :=
    (hsat0.of_memMut_field hmut1 (by gz_schema_field_tac : gzStateSchema.field? "x" = some _) (by change 0 + 0 ≤ 0 + 0; omega) (by change 0 + 0 + 4 ≤ 0 + 0 + 24; omega)).sub_vals
      fun k v hv => if hm : k = "mode" then by subst hm; simpa [FieldVals.set, FieldVals.clear, FieldVals.empty] using hv else by simp [FieldVals.set, FieldVals.empty, hm] at hv
  have heff1 := OSLocalEffect.step_range_mem heff0 hmut1 (by simp [hgz_m]) (.head _) (by change 0 ≤ 0 + 0; omega) (by change 0 + 0 + 4 ≤ 4; omega)
  have herr1 : m1.blocks os.errnoBlk = m.blocks os.errnoBlk := hmut1.2.1 os.errnoBlk hgz_ne_err.symm
  gz_steps h; gz_write_discard h, hsat1, "past"; apply vcCast_i32; refine ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
  have heff2 := OSLocalEffect.step_range_mem heff1 hmut2 (Option.isSome_iff_exists.mpr hsat1.blk_some) (.tail _ (.tail _ (.head _))) (by change 88 ≤ 0 + 92; omega) (by change 0 + 92 + 4 ≤ 96; omega)
  have herr2 : m2.blocks os.errnoBlk = m.blocks os.errnoBlk := (hmut2.2.1 os.errnoBlk hgz_ne_err.symm).trans herr1
  let regs0 : RegEnv := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy))]
  let J1 : SymState → Prop := fun s3 => s3.regs = regs0 ∧ s3.stack = [] ∧ s3.os = os ∧
    OSLocalEffect m s3.mem os os (gzResetPreErrRanges gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) ∧
    s3.mem.blocks os.errnoBlk = m.blocks os.errnoBlk ∧ StructAt prog.tags s3.mem gw.gzBid 0 gzStateSchema true (FieldVals.empty.set "past" (.int .i32 0)) ∧
    readNatField? prog.tags s3.mem (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 ∧
    (mode = 7247 → readIntField? prog.tags s3.mem (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 ∧ readIntField? prog.tags s3.mem (.ptr gw.gzBid 0) "gz_state" "how" = some 0 ∧ readIntField? prog.tags s3.mem (.ptr gw.gzBid 0) "gz_state" "junk" = some (-1)) ∧
    (mode = 31153 → readIntField? prog.tags s3.mem (.ptr gw.gzBid 0) "gz_state" "reset" = some 0)
  apply vcStmtListGen_split1 J1
  · gz_steps h; gz_read h, hsat2, "mode"; gz_steps h; refine vcBinary_i32_eq ?_
    rcases hmode_or with rfl | rfl
    · dsimp only [IntKind.bits]; gz_steps h; gz_write_discard h, hsat2, "eof"; apply vcCast_i32; refine ⟨vst_int _, fun m3a _ hsat3a hmut3a => ?_⟩
      have heff3a := OSLocalEffect.step_range_mem heff2 hmut3a (Option.isSome_iff_exists.mpr hsat2.blk_some) (.tail _ (.tail _ (.head _))) (by change 88 ≤ 0 + 88; omega) (by change 0 + 88 + 4 ≤ 96; omega)
      gz_steps h; gz_write_discard h, hsat3a, "how"; apply vcCast_i32; refine ⟨vst_int _, fun m3b _ hsat3b hmut3b => ?_⟩
      have heff3b := OSLocalEffect.step_range_mem heff3a hmut3b (Option.isSome_iff_exists.mpr hsat3a.blk_some) (.tail _ (.head _)) (by change 68 ≤ 0 + 72; omega) (by change 0 + 72 + 4 ≤ 80; omega)
      gz_steps h; refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) (by decide) ?_
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_; gz_write_direct hsat3b, "junk"; apply vcCast_i32; refine ⟨vst_int _, fun m3c _ hsat3c hmut3c => ?_⟩
      have heff3c := OSLocalEffect.step_range_mem heff3b hmut3c (Option.isSome_iff_exists.mpr hsat3b.blk_some) (.tail _ (.head _)) (by change 68 ≤ 0 + 68; omega) (by change 0 + 68 + 4 ≤ 80; omega)
      have hhave3c : readNatField? prog.tags m3c (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 :=
        (((hsx1.of_memMut_disjoint hmut2 (Or.inr (by change 0 + 24 ≤ 0 + 92; omega))).of_memMut_disjoint hmut3a (Or.inr (by change 0 + 24 ≤ 0 + 88; omega))).of_memMut_disjoint hmut3b (Or.inr (by change 0 + 24 ≤ 0 + 72; omega)) |>.of_memMut_disjoint hmut3c (Or.inr (by change 0 + 24 ≤ 0 + 68; omega))).readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl
      exact ⟨rfl, rfl, rfl, heff3c, ((hmut3c.2.1 os.errnoBlk hgz_ne_err.symm).trans ((hmut3b.2.1 os.errnoBlk hgz_ne_err.symm).trans (hmut3a.2.1 os.errnoBlk hgz_ne_err.symm))).trans herr2,
        hsat3c.sub_vals (fun k v hv => if hk : k = "past" then by subst hk; simpa [FieldVals.set, FieldVals.empty] using hv else by simp [FieldVals.set, FieldVals.empty, hk] at hv),
        hhave3c, fun _ => ⟨hsat3c.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide), hsat3c.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide), hsat3c.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)⟩, fun h => by cases h⟩
    · apply vcBranch_int_eq_zero (by decide)
      gz_write_discard h, hsat2, "reset"; apply vcCast_i32; refine ⟨vst_int _, fun m3 _ hsat3 hmut3 => ?_⟩
      have heff3 := OSLocalEffect.step_range_mem heff2 hmut3 (Option.isSome_iff_exists.mpr hsat2.blk_some) (.tail _ (.tail _ (.tail _ (.head _)))) (by change 104 ≤ 0 + 104; omega) (by change 0 + 104 + 4 ≤ 108; omega)
      have hhave3 : readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 :=
        ((hsx1.of_memMut_disjoint hmut2 (Or.inr (by change 0 + 24 ≤ 0 + 92; omega))).of_memMut_disjoint hmut3 (Or.inr (by change 0 + 24 ≤ 0 + 104; omega))).readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl
      exact ⟨rfl, rfl, rfl, heff3, (hmut3.2.1 os.errnoBlk hgz_ne_err.symm).trans herr2,
        hsat3.sub_vals (fun k v hv => if hk : k = "past" then by subst hk; simpa [FieldVals.set, FieldVals.empty] using hv else by simp [FieldVals.set, FieldVals.empty, hk] at hv),
        hhave3, (fun h => by cases h), fun _ => hsat3.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)⟩
  · rintro ⟨r3, stk3, m3, os3⟩ ⟨hregs3, hstk3, hos3, heff3, herr3, hsat3, hhave3, hr_flds3, hw_flds3⟩
    dsimp only at hregs3 hstk3 hos3 heff3 herr3 hsat3 hhave3 hr_flds3 hw_flds3; subst r3 stk3 os3; dsimp only [regs0]
    gz_steps h; gz_write_discard h, hsat3, "again"; apply vcCast_i32; refine ⟨vst_int _, fun m4 _ hsat4 hmut4 => ?_⟩
    have heff4 := OSLocalEffect.step_range_mem heff3 hmut4 (Option.isSome_iff_exists.mpr hsat3.blk_some) (.tail _ (.head _)) (by change 68 ≤ 0 + 76; omega) (by change 0 + 76 + 4 ≤ 80; omega)
    gz_steps h; gz_write_discard h, hsat4, "skip"; apply vcCast_i32_to_i64; refine ⟨vst_int _, fun m5 _ hsat5 hmut5 => ?_⟩
    have heff5 := OSLocalEffect.step_range_mem heff4 hmut5 (Option.isSome_iff_exists.mpr hsat4.blk_some) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by change 112 ≤ 0 + 112; omega) (by change 0 + 112 + 8 ≤ 120; omega)
    have herr5 : m5.blocks os.errnoBlk = m.blocks os.errnoBlk := ((hmut5.2.1 os.errnoBlk hgz_ne_err.symm).trans (hmut4.2.1 os.errnoBlk hgz_ne_err.symm)).trans herr3
    gz_steps h; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    have hsp_eq : specs "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
      have hsym : (gz_errorCoreSpec h userExt).spec.sym = "gz_error" := (gz_errorCoreSpec h userExt).sym_eq; dsimp only [specs]; rw [← hsym]; exact SpecEnv.insert_self _ _
    rw [hsp_eq]; dsimp only [Option.map_some, CallSpec.toCallContract]
    refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm, by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
    gz_steps h; rw [coerceCallArgs_gz_error_ok_null h userExt gw.gzBid, (gz_errorCoreSpec h userExt).pre_eq, (gz_errorCoreSpec h userExt).post_eq]
    have hnt5 : ∀ x, x ≠ gw.gzBid → ¬ TouchesBlock (gzResetPreErrRanges gw.gzBid) x := by rintro x hne ⟨r, hr, hrx⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact hne hrx.symm
    have hlib5 : LibGlobalsOk prog gEnv m0 os0 m5 os := OSLocalEffect.to_libGlobalsOk hlib heff5 (fun b hm0b _ => ⟨
      fun ht => by have hbg : b = gw.gzBid := Classical.byContradiction fun hne => hnt5 b hne ht; subst hbg; have hn0 := (hfresh gw.gzBid (by simp [GzWitness.ownedList])).1; cases hm0 : m0.blocks gw.gzBid <;> simp [hm0] at hm0b hn0,
      id, id, fun _ => rfl⟩) (fun _ => rfl)
    have hpb_eq5 : m5.blocks gw.pathBid = m.blocks gw.pathBid := heff5.2.2.2.2.1 gw.pathBid (by simp [hpb_m]) (hnt5 _ hpath_ne_gz) id id (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.pathBid (by simp [GzWitness.ownedList])).2) (fun _ => rfl)
    have hpath5 : readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
      rw [readField?_gz_of_osLocalEffect h heff5 hgz_m hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "path" = some _) (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact hpath_f
    have herr_f5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "err" = some curErr := by
      unfold readIntField?; rw [readField?_gz_of_osLocalEffect h heff5 hgz_m hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact hcurErr_f
    have hmsg_f5 : readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "msg" = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" :=
      readField?_gz_of_osLocalEffect h heff5 hgz_m hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "msg" = some _) (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))
    have hgz_blk5 : HeapRwBlock m5 gw.gzBid 248 8 := let ⟨blk5, hb5, hm5, _⟩ := heff5.2.2.2.2.2.1 gw.gzBid gzBlk0 hgz_m hgz_ne_err (Or.inl ⟨(gw.gzBid, 0, 4), .head _, rfl⟩) id (fun _ => rfl)
      ⟨blk5, hb5, hm5.2.2.2.1.trans hgz_k, hm5.2.2.1.trans hgz_p, hm5.1.symm ▸ hgz_sz, hm5.2.1.symm ▸ hgz_al⟩
    refine ⟨⟨hlib5, .ptr gw.gzBid 0, 0, .null, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, hgz_blk5,
      (fun b hb => hfresh b (by simp only [List.mem_cons, List.mem_append, GzWitness.ownedList] at hb ⊢; exact hb.elim (fun h1 => Or.inl (Or.inl (Or.inl (Or.inl h1)))) fun h2 => h2.elim (fun h3 => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h3))))) (fun hm => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hm))))))),
      hpath5, ⟨pblk, hpb_eq5.trans hpb_m, hpk_m, hpp_m, plen, by rwa [strlenAt_of_blocks_eq hpb_eq5]⟩, ⟨curErr, herr_f5, ?_⟩, hpath_ne_gz, hmb_ne, Or.inl rfl, (fun _ h => by cases h)⟩, ?_⟩
    · cases hmq : gw.msg? with
      | none => rw [hmq] at hmsg_match; rw [hmsg_f5]; exact hmsg_match.imp id fun ⟨hm4, mp, hmp, mb0, mo0, _, hmp_eq, _⟩ => ⟨hm4, mb0, mo0, hmp_eq ▸ hmp⟩
      | some mb => rw [hmq] at hmsg_match; rw [hmsg_f5]; obtain ⟨hne4, hmf, mblk, hmb, hmk, hmp, mlen, hmlen⟩ := hmsg_match
                   have hmb_eq5 : m5.blocks mb = m.blocks mb := heff5.2.2.2.2.1 mb (by simp [hmb]) (hnt5 _ (hmb_ne mb hmq).1) id id (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh mb (by simp [GzWitness.ownedList, hmq])).2) (fun _ => rfl)
                   exact ⟨hne4, hmf, mblk, hmb_eq5.trans hmb, hmk, hmp, mlen, by rwa [strlenAt_of_blocks_eq hmb_eq5]⟩
    · rintro rv_e m6 os6 ⟨rfl, hos6, _, _, _, gzBid_e, _, msgBid_e?, msgBid'_e?, hargs_e, hst_e, _, heff_e, hnull_e, hmn_e, hfr_e, _, herr_e⟩; subst os6
      injection hargs_e with h1_e hrest_e; subst h1_e; injection hst_e with hgz_eq; subst hgz_eq
      injection hrest_e with h2_e hrest2_e; cases h2_e; injection hrest2_e with h3_e _; subst h3_e
      obtain ⟨hmb'_none, herr_e_eq⟩ := hnull_e rfl; subst hmb'_none
      have hmsgBid_eq : msgBid_e? = gw.msg? := by
        cases hme : msgBid_e? with
        | none => cases hmg : gw.msg? with | none => rfl | some mb0 => exfalso; rw [hmg] at hmsg_match; exact (hmn_e hme).elim (fun hnull5 => by rw [hmsg_f5, hmsg_match.2.1] at hnull5; cases hnull5) (fun hm4_5 => by rw [herr_f5] at hm4_5; cases hm4_5; exact hmsg_match.1 rfl)
        | some mb => obtain ⟨hmf5, ⟨e5, he5, hne4_5⟩, _⟩ := hfr_e mb hme
                     cases hmg : gw.msg? with
                     | none => exfalso; rw [hmg] at hmsg_match; exact hmsg_match.elim (fun hnull => by rw [hmsg_f5, hnull] at hmf5; cases hmf5) (fun ⟨hm4, _⟩ => by rw [herr_f5] at he5; cases he5; exact hne4_5 hm4)
                     | some mb0 => rw [hmg] at hmsg_match; rw [hmsg_f5, hmsg_match.2.1] at hmf5; cases hmf5; rfl
      subst hmsgBid_eq
      have heff6 : OSLocalEffect m m6 os os (gzResetMutRanges gw.gzBid) (fun _ => False) (fun _ => False) (fun b => gw.msg? = some b) :=
        OSLocalEffect.trans_subrange_free heff5 (heff_e.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => by cases h))
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl
                          · exact ⟨(gw.gzBid, 0, 4), by simp, rfl, by dsimp only; decide, by dsimp only; decide⟩
                          · exact ⟨(gw.gzBid, 68, 80), by simp, rfl, by dsimp only; decide, by dsimp only; decide⟩
                          · exact ⟨(gw.gzBid, 88, 96), by simp, rfl, by dsimp only; decide, by dsimp only; decide⟩
                          · exact ⟨(gw.gzBid, 104, 108), by simp, rfl, by dsimp only; decide, by dsimp only; decide⟩
                          · exact ⟨(gw.gzBid, 112, 136), by simp, rfl, by dsimp only; decide, by dsimp only; decide⟩)
          (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨(gw.gzBid, 112, 136), by simp, rfl, by dsimp only; decide, by dsimp only; decide⟩)
          (fun x hx => by have hx_eq : gw.msg? = some x := hx; rw [hx_eq] at hmsg_match
                          exact ⟨Option.isSome_iff_exists.mpr ⟨_, hmsg_match.2.2.choose_spec.1⟩, hnt5 x (hmb_ne x hx_eq).1, by rw [hlib.2.2.errnoBlkEq]; exact (hfresh x (by simp [GzWitness.ownedList, hx_eq])).2⟩)
      have herr6 : m6.blocks os.errnoBlk = m.blocks os.errnoBlk := herr_e_eq.trans herr5
      have hgz_blk6 : HeapRwBlock m6 gw.gzBid 248 8 := let ⟨blk6, hb6, hm6, _⟩ := heff6.2.2.2.2.2.1 gw.gzBid gzBlk0 hgz_m hgz_ne_err (Or.inl ⟨(gw.gzBid, 0, 4), .head _, rfl⟩) hgz_not_msg (fun _ => rfl)
        ⟨blk6, hb6, hm6.2.2.2.1.trans hgz_k, hm6.2.2.1.trans hgz_p, hm6.1.symm ▸ hgz_sz, hm6.2.1.symm ▸ hgz_al⟩
      have hpath6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
        rw [readField?_gz_of_osLocalEffect h heff6 hgz_m hgz_ne_err hgz_not_msg (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "path" = some _) (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact hpath_f
      have hsat6 := gzState_to_structAt_empty h hgz_blk6 hpath6; have hsx6 : StructAt prog.tags m6 gw.gzBid 0 gzFileSchema true FieldVals.empty := by simpa using gzState_x_member hsat6 hok_x
      gz_steps h; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) ?_
      gz_steps h; refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m6, os := os }) hsx6 (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
      apply vcCast_i32_to_i64; refine ⟨vst_int _, fun m7 _ hsx7 hmut7 => ?_⟩
      have heff7 := OSLocalEffect.step_range_mem heff6 hmut7 (Option.isSome_iff_exists.mpr hsx6.blk_some) (.tail _ (.head _)) (by change 16 ≤ 0 + 16; omega) (by change 0 + 16 + 8 ≤ 24; omega)
      have herr7 : m7.blocks os.errnoBlk = m.blocks os.errnoBlk := (hmut7.2.1 os.errnoBlk hgz_ne_err.symm).trans herr6
      have hsat7 := hsat6.of_memMut_field hmut7 (by gz_schema_field_tac : gzStateSchema.field? "x" = some _) (by change 0 + 0 ≤ 0 + 16; omega) (by change 0 + 16 + 8 ≤ 0 + 0 + 24; omega)
      have hsz7 : StructAt prog.tags m7 gw.gzBid 136 zStreamSchema true FieldVals.empty := by simpa using gzState_strm_member hsat7 hok_z
      gz_steps h; refine vcExprDiscard_assign_member_arrow_strm_avail_in h rfl (by decide) ?_
      gz_steps h; refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m7, os := os }) hsz7 (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
      apply vcCast_i32_to_u32; refine ⟨vst_int _, fun m8 _ hsz8 hmut8 => ?_⟩
      have heff8 := OSLocalEffect.step_range_mem heff7 hmut8 (Option.isSome_iff_exists.mpr hsz7.blk_some) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by change 144 ≤ 136 + 8; omega) (by change 136 + 8 + 4 ≤ 148; omega)
      have herr8 : m8.blocks os.errnoBlk = m.blocks os.errnoBlk := (hmut8.2.1 os.errnoBlk hgz_ne_err.symm).trans herr7
      have hnt8 : ∀ x, x ≠ gw.gzBid → ¬ TouchesBlock (gzResetMutRanges gw.gzBid) x := by rintro x hne ⟨r, hr, hrx⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hne hrx.symm
      have hlib8 : LibGlobalsOk prog gEnv m0 os0 m8 os := OSLocalEffect.to_libGlobalsOk hlib heff8 (fun b hm0b _ => ⟨
        fun ht => by have hbg : b = gw.gzBid := Classical.byContradiction fun hne => hnt8 b hne ht; subst hbg; have hn0 := (hfresh gw.gzBid (by simp [GzWitness.ownedList])).1; cases hm0 : m0.blocks gw.gzBid <;> simp [hm0] at hm0b hn0,
        id, fun hmb => by have hn0 := (hfresh b (by simp [GzWitness.ownedList, hmb])).1; cases hm0 : m0.blocks b <;> simp [hm0] at hm0b hn0, fun _ => rfl⟩) (fun _ => rfl)
      have hstk8 := OSLocalEffect.to_stackPostPreserved_lib hlib heff8 rfl
        (fun b blk hb hk => ⟨(fun ht => by have hbg : b = gw.gzBid := Classical.byContradiction fun hne => hnt8 b hne ht; subst hbg; rw [hgz_m] at hb; cases hb; rw [hgz_k] at hk; cases hk), id⟩)
      have hfp8 : FramePreserved m m8 (fun b => b = gw.gzBid ∨ gw.msg? = some b) :=
        OSLocalEffect.to_framePreserved_no_errno heff8 herr8 rfl (fun b _ hna => ⟨hnt8 b (fun h => hna (Or.inl h)), id, fun h => hna (Or.inr h)⟩) (fun _ _ _ hf => hf)
      have hnhl8 : NoHeapLeak m m8 (fun _ => False) := OSLocalEffect.to_noHeapLeak heff8 (fun _ h => h)
      have hfr8 : ∀ mb, gw.msg? = some mb → m8.blocks mb = none := fun mb hmb => (hmut8.2.1 mb (hmb_ne mb hmb).1).trans ((hmut7.2.1 mb (hmb_ne mb hmb).1).trans (hfr_e mb hmb).2.2)
      have hgz_blk8 : HeapRwBlock m8 gw.gzBid 248 8 := let ⟨blk8, hb8, hm8, _⟩ := heff8.2.2.2.2.2.1 gw.gzBid gzBlk0 hgz_m hgz_ne_err (Or.inl ⟨(gw.gzBid, 0, 4), .head _, rfl⟩) hgz_not_msg (fun _ => rfl)
        ⟨blk8, hb8, hm8.2.2.2.1.trans hgz_k, hm8.2.2.1.trans hgz_p, hm8.1.symm ▸ hgz_sz, hm8.2.1.symm ▸ hgz_al⟩
      have hpb_eq8 : m8.blocks gw.pathBid = m.blocks gw.pathBid := heff8.2.2.2.2.1 gw.pathBid (by simp [hpb_m]) (hnt8 _ hpath_ne_gz) id (fun hmb => (hmb_ne gw.pathBid hmb).2 rfl) (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.pathBid (by simp [GzWitness.ownedList])).2) (fun _ => rfl)
      have hpres_gz8 : ∀ (fld : String) (fd : FieldDesc), gzStateSchema.field? fld = some fd →
          (∀ r ∈ gzResetMutRanges gw.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) →
          readField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
        fun _ _ hf hd => readField?_gz_of_osLocalEffect h heff8 hgz_m hgz_ne_err hgz_not_msg (fun _ => rfl) hf (fun r hr _ => hd r hr)
      have hdisj_rst : ∀ lo hi : Nat, (4 ≤ lo ∨ hi ≤ 0) → (24 ≤ lo ∨ hi ≤ 16) → (80 ≤ lo ∨ hi ≤ 68) → (96 ≤ lo ∨ hi ≤ 88) →
          (108 ≤ lo ∨ hi ≤ 104) → (136 ≤ lo ∨ hi ≤ 112) → (148 ≤ lo ∨ hi ≤ 144) →
          ∀ r ∈ gzResetMutRanges gw.gzBid, r.2.2 ≤ lo ∨ hi ≤ r.2.1 := by
        intro lo hi h1 h2 h3 h4 h5 h6 h7 r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hpath8 : readField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
        rw [hpres_gz8 "path" _ (by gz_schema_field_tac) (hdisj_rst _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact hpath_f
      have hpb_hrw8 : HeapRwBlock m8 gw.pathBid (plen + 1) 1 := by
        obtain ⟨_, hb0, _, _, hlt⟩ := strlenAt_spec hplen_m; rw [hpb_m] at hb0; cases hb0
        exact ⟨pblk, hpb_eq8.trans hpb_m, hpk_m, hpp_m, by omega, pblk.alignPos⟩
      obtain ⟨blk6, hb6, _⟩ := hgz_blk6; obtain ⟨blk7, hb7, _⟩ := hmut7.2.2 blk6 hb6
      obtain ⟨blk3, hb3, _⟩ := heff3.2.2.2.2.2.1 gw.gzBid gzBlk0 hgz_m hgz_ne_err (Or.inl ⟨(gw.gzBid, 0, 4), .head _, rfl⟩) id (fun _ => rfl)
      obtain ⟨blk4, hb4, _⟩ := hmut4.2.2 blk3 hb3
      have hgz_m6_m8 : ∀ (fld : String) (fd : FieldDesc), gzStateSchema.field? fld = some fd →
          (24 ≤ fd.off ∨ fd.off + fd.sz ≤ 16) → (148 ≤ fd.off ∨ fd.off + fd.sz ≤ 144) →
          readField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld :=
        fun _ _ hf hd1 hd2 =>
          (readField?_gz_of_memMutRange h hmut8 hb7 hgz_ne_err hf (by change 136 + 8 + 4 ≤ _ ∨ _ ≤ 136 + 8; omega)).trans
            (readField?_gz_of_memMutRange h hmut7 hb6 hgz_ne_err hf (by change 0 + 16 + 8 ≤ _ ∨ _ ≤ 0 + 16; omega))
      have hgz_m5_m6 : ∀ (fld : String) (fd : FieldDesc), gzStateSchema.field? fld = some fd →
          (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) →
          readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" fld :=
        fun _ _ hf hd => readField?_gz_of_osLocalEffect h heff_e hgz_blk5.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) hf
          (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
      have hgz_m3_m5 : ∀ (fld : String) (fd : FieldDesc), gzStateSchema.field? fld = some fd →
          (80 ≤ fd.off ∨ fd.off + fd.sz ≤ 76) → (120 ≤ fd.off ∨ fd.off + fd.sz ≤ 112) →
          readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld :=
        fun _ _ hf hd1 hd2 =>
          (readField?_gz_of_memMutRange h hmut5 hb4 hgz_ne_err hf (by change 0 + 112 + 8 ≤ _ ∨ _ ≤ 0 + 112; omega)).trans
            (readField?_gz_of_memMutRange h hmut4 hb3 hgz_ne_err hf (by change 0 + 76 + 4 ≤ _ ∨ _ ≤ 0 + 76; omega))
      obtain ⟨e6, he6, _, _, hnull_e6, hmsg6⟩ := herr_e; have he6_0 : e6 = 0 := hnull_e6 rfl; subst he6_0
      have hmsg8 : readField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "msg" = some .null := by
        rw [hgz_m6_m8 "msg" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hmsg6
      have herr8_f : readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 := by
        unfold readIntField?; rw [hgz_m6_m8 "err" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact he6
      have hpast8 : readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "past" = some 0 := by
        unfold readIntField?; rw [hgz_m6_m8 "past" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "past" _ (by gz_schema_field_tac) (by decide)]
        exact hsat5.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
      have hagain8 : readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "again" = some 0 := by
        unfold readIntField?; rw [hgz_m6_m8 "again" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "again" _ (by gz_schema_field_tac) (by decide)]
        exact hsat5.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
      have hskip8 : readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
        unfold readIntField?; rw [hgz_m6_m8 "skip" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "skip" _ (by gz_schema_field_tac) (by decide)]
        exact hsat5.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
      have hhave8 : readNatField? prog.tags m8 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 := by
        unfold readNatField? readField? at hhave3 ⊢
        rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq] at hhave3 ⊢
        simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hhave3 ⊢
        have h0_eq : Int64.ofInt ((0 : Nat) : Int) = (0 : Int64) := rfl; rw [h0_eq] at hhave3 ⊢
        rw [readVal_eq_of_memMutRange hmut8 hb7 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 136 + 8; omega)),
            readVal_eq_of_memMutRange hmut7 hb6 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 16; omega)),
            readVal_eq_of_osLocalEffect_ranges heff_e hgz_blk5.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) (by decide)
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [sizeofTy_int]; decide)),
            readVal_eq_of_memMutRange hmut5 hb4 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 112; omega)),
            readVal_eq_of_memMutRange hmut4 hb3 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 76; omega))]
        exact hhave3
      have hpos8 : readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some 0 :=
        (hsx7.of_memMut_disjoint hmut8 (Or.inr (by change 0 + 24 ≤ 136 + 8; omega))).readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
      have hav8 : readNatField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 :=
        hsz8.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
      have hgz_inv8 : GzStateInv prog.tags gEnv m8 { gw with msg? := none } := by
        have hroG8 : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m8.blocks b = m.blocks b := by
          intro b blk hbm hbk hbp
          have hne_g : b ≠ gw.gzBid := fun heq => by subst heq; rw [hgz_m] at hbm; cases hbm; rw [hgz_k] at hbk; cases hbk
          have hne_m : ¬ (gw.msg? = some b) := fun hmb => by
            obtain ⟨_, hfb, hfk, _⟩ := heff8.2.2.2.2.2.2.2.1 b hmb; rw [hbm] at hfb; cases hfb; rw [hbk] at hfk; cases hfk
          have hne_e : b ≠ os.errnoBlk := fun heq => by
            subst heq; obtain ⟨eb, heb, _, _, hep, _⟩ := hlib.2.2.errnoValid; rw [heb] at hbm; cases hbm; rw [hep] at hbp; cases hbp
          exact heff8.2.2.2.2.1 b (by simp [hbm]) (hnt8 b hne_g) id hne_m hne_e (fun _ => rfl)
        have hst_pres : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd → 148 ≤ 136 + fd.off ∨ 136 + fd.off + fd.sz ≤ 144 →
            readField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
          fun _ _ hf hd => readField?_strm_of_osLocalEffect h heff8 hgz_m hgz_ne_err hgz_not_msg (fun _ => rfl) hf
            (fun r hr _ => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
        have hother_pres : ∀ b, b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? → (m.blocks b).isSome = true → m8.blocks b = m.blocks b := by
          intro b hb hbm; obtain ⟨hmg, hng, hnm⟩ := gw_owned_other_ne hnd hb
          exact heff8.2.2.2.2.1 b hbm (hnt8 b hng) id hnm (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh b hmg).2) (fun _ => rfl)
        have hgz_eq8 : ∀ fld fd, gzStateSchema.field? fld = some fd →
            (4 ≤ fd.off ∨ fd.off + fd.sz ≤ 0) → (24 ≤ fd.off ∨ fd.off + fd.sz ≤ 16) → (80 ≤ fd.off ∨ fd.off + fd.sz ≤ 68) →
            (96 ≤ fd.off ∨ fd.off + fd.sz ≤ 88) → (108 ≤ fd.off ∨ fd.off + fd.sz ≤ 104) → (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 112) →
            (148 ≤ fd.off ∨ fd.off + fd.sz ≤ 144) →
            readField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
          fun fld fd hf h1 h2 h3 h4 h5 h6 h7 => hpres_gz8 fld fd hf (hdisj_rst _ _ h1 h2 h3 h4 h5 h6 h7)
        refine ⟨gw_nodup_clear_msg hnd, hgz_blk8, ⟨plen, hpb_hrw8, by rwa [strlenAt_of_blocks_eq hpb_eq8], hpath8⟩, hmsg8,
          mode, fd_v, size, want, direct, 0, 0, level, strat, 0, 0, 0, 0,
          by unfold readIntField?; rw [hgz_eq8 "mode" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hmode_f,
          by unfold readIntField?; rw [hgz_eq8 "fd" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hfd_f,
          by unfold readNatField?; rw [hgz_eq8 "size" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsize_f,
          by unfold readNatField?; rw [hgz_eq8 "want" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwant_f,
          by unfold readIntField?; rw [hgz_eq8 "direct" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hdir_f,
          hagain8, hpast8,
          by unfold readIntField?; rw [hgz_eq8 "level" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlev_f,
          by unfold readIntField?; rw [hgz_eq8 "strategy" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hstr_f,
          hskip8, herr8_f, hhave8, hpos8,
          hmode_or, ⟨(fun h => by cases h), by decide, by decide⟩, hwant_lo, hwant_hi, hsize_or,
          by decide, by decide, by decide, by decide, (fun _ => by decide), ?_, ?_, ?_, ?_, ?_⟩
        · intro hm_r; obtain ⟨heof3, hhow3, hjunk3⟩ := hr_flds3 hm_r; obtain ⟨start, hstart_f, hstart_0⟩ := hstart_r hm_r
          refine ⟨-1, 0, start, 0,
            by unfold readIntField?; rw [hgz_m6_m8 "junk" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "junk" _ (by gz_schema_field_tac) (by decide), hgz_m3_m5 "junk" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hjunk3,
            by unfold readIntField?; rw [hgz_m6_m8 "how" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "how" _ (by gz_schema_field_tac) (by decide), hgz_m3_m5 "how" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hhow3,
            by unfold readIntField?; rw [hgz_eq8 "start" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hstart_f,
            by unfold readIntField?; rw [hgz_m6_m8 "eof" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "eof" _ (by gz_schema_field_tac) (by decide), hgz_m3_m5 "eof" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact heof3,
            hstart_0, by decide, (fun _ => rfl), (fun _ => Or.inl rfl), (fun h1 => by cases h1), (fun hne => False.elim (hne rfl))⟩
        · intro hm_w; refine ⟨0, ?_⟩
          unfold readIntField?; rw [hgz_m6_m8 "reset" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "reset" _ (by gz_schema_field_tac) (by decide), hgz_m3_m5 "reset" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hw_flds3 hm_w
        · intro hsz0; subst hsz0; obtain ⟨h1, h2, h3⟩ := hsz0_pre hsize_f; exact ⟨h1, h2, h3, rfl, rfl, hav8, hdir_r, hdir_w⟩
        · rintro ⟨hsz_pos, hm_r⟩
          rcases hszp_pre size hsize_f hsz_pos with ⟨_, _, _, _, m', _, sz', _, d', _, _, _, _, _, _, _, _,
            hm', _, hsz', _, hd', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr_m, _⟩
          rw [hmode_f] at hm'; cases hm'; rw [hsize_f] at hsz'; cases hsz'; rw [hdir_f] at hd'; cases hd'
          obtain ⟨hd_b, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw,
            hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f,
            hiw, hacc, hhead, ⟨smsg, hsmsg_f, hsmsg_ok⟩, ⟨nextIn, availIn, hni_f, _, hni_ok⟩, _⟩ := hr_m ⟨hsz_pos, hm_r⟩
          have hin_eq : m8.blocks inBid = m.blocks inBid := hother_pres inBid (by rw [hinw]; simp) (by simp [hin_m])
          have hout_eq : m8.blocks outBid = m.blocks outBid := hother_pres outBid (by rw [houtw]; simp) (by simp [hout_m])
          have hiw_eq : ∀ b ∈ iw.ownedList, m8.blocks b = m.blocks b := fun b hb =>
            hother_pres b (by rw [hstrw]; simp [GzWitness.streamOwnedList, hb]) (by obtain ⟨_, hbi, _, _⟩ := hiw.owned_heap b hb; simp [hbi])
          refine ⟨hd_b, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw, hin_eq.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
            by rw [hpres_gz8 "in" _ (by gz_schema_field_tac) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact hin_f,
            hout_eq.trans hout_m, hout_k, hout_p, hout_sz, hout_al,
            by rw [hpres_gz8 "out" _ (by gz_schema_field_tac) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact hout_f,
            InflateStateInv.congr_blocks rfl hiw_eq
              ⟨hst_pres "state" _ (by gz_schema_field_tac) (by decide), hst_pres "zalloc" _ (by gz_schema_field_tac) (by decide),
               hst_pres "zfree" _ (by gz_schema_field_tac) (by decide), hst_pres "opaque" _ (by gz_schema_field_tac) (by decide)⟩ hroG8 hiw,
            ⟨let ⟨a, ha⟩ := hacc.1; ⟨a, by unfold readNatField?; rw [hst_pres "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
             let ⟨a, ha⟩ := hacc.2.1; ⟨a, by unfold readNatField?; rw [hst_pres "total_out" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
             let ⟨a, ha⟩ := hacc.2.2.1; ⟨a, by unfold readNatField?; rw [hst_pres "adler" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
             let ⟨a, ha⟩ := hacc.2.2.2; ⟨a, by unfold readIntField?; rw [hst_pres "data_type" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩⟩,
            by rw [readField?_congr_block prog.tags (hiw_eq iw.stBid (List.Mem.head _))]; exact hhead,
            ⟨smsg, by rw [hst_pres "msg" _ (by gz_schema_field_tac) (by decide)]; exact hsmsg_f,
              hsmsg_ok.imp id fun ⟨mb, mblk, heq, hbm, hbk, hbp, ml, hml⟩ =>
                ⟨mb, mblk, heq, (hroG8 mb mblk hbm hbk hbp).trans hbm, hbk, hbp, ml, by rwa [strlenAt_of_blocks_eq (hroG8 mb mblk hbm hbk hbp)]⟩⟩,
            ⟨nextIn, 0, by rw [hst_pres "next_in" _ (by gz_schema_field_tac) (by decide)]; exact hni_f, hav8,
              Or.inl ⟨rfl, hni_ok.elim And.right fun ⟨o, heq, hle, _⟩ => Or.inr ⟨o, by omega, heq⟩⟩⟩,
            fun _ => ⟨Nat.zero_le _, Or.inl rfl⟩⟩
        · rintro ⟨hsz_pos, hm_w⟩
          rcases hszp_pre size hsize_f hsz_pos with ⟨_, _, _, _, m', _, sz', _, d', _, _, _, _, _, _, _, _,
            hm', _, hsz', _, hd', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw_m⟩
          rw [hmode_f] at hm'; cases hm'; rw [hsize_f] at hsz'; cases hsz'; rw [hdir_f] at hd'; cases hd'
          obtain ⟨hd_b, _, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, hwi, hdir1, hdir0⟩ := hw_m ⟨hsz_pos, hm_w⟩
          have hin_eq8 : m8.blocks inBid = m.blocks inBid := hother_pres inBid (by rw [hinw]; simp) (by simp [hin_m])
          obtain ⟨nextIn, availIn, hni_f, _, hni_ok⟩ := hwi rfl
          refine ⟨hd_b, rfl, inBid, inBlk, hinw, hin_eq8.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
            by rw [hpres_gz8 "in" _ (by gz_schema_field_tac) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact hin_f,
            fun _ => ⟨nextIn, 0, by rw [hst_pres "next_in" _ (by gz_schema_field_tac) (by decide)]; exact hni_f, hav8,
              Or.inl ⟨rfl, hni_ok.elim And.right fun ⟨o, heq, hle, _⟩ => Or.inr ⟨o, by omega, heq⟩⟩⟩, hdir1, ?_⟩
          intro hd0
          obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f,
            hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytes, hslk_d⟩ := hdir0 hd0
          have hout_eq : m8.blocks outBid = m.blocks outBid := hother_pres outBid (by rw [houtw]; simp) (by simp [hout_m])
          have hdw_eq : ∀ b ∈ dw.ownedList, m8.blocks b = m.blocks b := fun b hb =>
            hother_pres b (by rw [hstrw]; simp [GzWitness.streamOwnedList, hb]) (by obtain ⟨_, hbd, _, _⟩ := hdw.owned_heap b hb; simp [hbd])
          have hxnext8 : readField? prog.tags m8 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) := by
            rw [readField?_eq_of_osLocalEffect_ranges heff8 hgz_m hgz_ne_err hgz_not_msg (fun _ => rfl)
              (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide)
              (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; rw [sizeofTy_ptr]; decide))]
            exact hxnext
          refine ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_eq.trans hout_m, hout_k, hout_p, hout_sz, hout_al,
            by rw [hpres_gz8 "out" _ (by gz_schema_field_tac) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact hout_f,
            DeflateStateInv.congr_blocks hdw_eq
              ⟨hst_pres "state" _ (by gz_schema_field_tac) (by decide), hst_pres "zalloc" _ (by gz_schema_field_tac) (by decide),
               hst_pres "zfree" _ (by gz_schema_field_tac) (by decide), hst_pres "opaque" _ (by gz_schema_field_tac) (by decide),
               hst_pres "adler" _ (by gz_schema_field_tac) (by decide)⟩ hdw,
            by rw [readField?_congr_block prog.tags (hdw_eq dw.stBid (.head _))]; exact hgzhd,
            ⟨wrap_v, by rw [readIntField?_congr_block prog.tags (hdw_eq dw.stBid (.head _))]; exact hwrap_f, hwrap_nz⟩,
            ⟨let ⟨a, ha⟩ := hacc.1; ⟨a, by unfold readNatField?; rw [hst_pres "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
             let ⟨a, ha⟩ := hacc.2.1; ⟨a, by unfold readNatField?; rw [hst_pres "total_out" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
             let ⟨a, ha⟩ := hacc.2.2.1; ⟨a, by unfold readNatField?; rw [hst_pres "adler" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
             let ⟨a, ha⟩ := hacc.2.2.2; ⟨a, by unfold readIntField?; rw [hst_pres "data_type" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩⟩,
            hxnext8, by rw [hst_pres "next_out" _ (by gz_schema_field_tac) (by decide)]; exact hno,
            by unfold readNatField?; rw [hst_pres "avail_out" _ (by gz_schema_field_tac) (by decide)]; exact havo, hle1, hle2, hbytes, hslk_d.congr_block (hdw_eq dw.stBid (.head _))⟩
      have heff_blk := OSLocalEffect.ranges_to_block1 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) heff8
      have hfrozen : FrozenGzResetPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] .void m8 os :=
        ⟨⟨rfl, hlib8, rfl, rfl, hstk8, rfl, .ptr gw.gzBid 0, gw, rfl, rfl, hfr8, hgz_inv8, hfp8, hnhl8⟩, gw, rfl, hgz_inv8, heff_blk⟩
      refine ⟨hfrozen, fun gw2 hargs2 hp2 hm2 hsz0_2 hszp_2 => ?_⟩
      injection hargs2 with hpeq2; injection hpeq2 with hgz2
      have hm1 : GzMsgMatch prog.tags m gw := by
        unfold GzMsgMatch; cases hmg : gw.msg? with
        | none => rw [hmg] at hmsg_match; exact hmsg_match.imp id fun ⟨hm4, _⟩ => by rw [hcurErr_f, hm4]
        | some mb => rw [hmg] at hmsg_match; exact ⟨by rw [hcurErr_f]; intro he; cases he; exact hmsg_match.1 rfl, hmsg_match.2.1⟩
      have heq_gw : gw = gw2 := gzWitness_unique_of_mem hgz2 hpath_f hp2 hm1 hm2 hsz0_pre hsz0_2 hszp_pre hszp_2 ⟨size, hsize_f⟩
      subst heq_gw
      exact ⟨hgz_inv8, heff_blk, hpos8, hhave8, hskip8, hpast8,
        gzStrmMsgSafe_of_osLocalEffect h heff8 hgz_m hgz_ne_err hgz_not_msg rfl
          (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)),
        fun hr => ⟨gzWriteRest_of_osLocalEffect_availZero h heff8 hgz_m hgz_ne_err hgz_not_msg rfl
          (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
          hav8 (fun sz hsz hpos => (hszp_2 sz hsz hpos).availIn_some) hr.1, GzReadRest.of_have0 hhave8⟩⟩

private theorem gz_reset_params_scalar : ∀ p ∈ gzlibTU_fn_gz_reset.params, isScalarPlaceTy p.ty = true :=
  fun p hp => by simp only [gzlibTU_fn_gz_reset, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl

private theorem gz_resetCorePost_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzResetPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzResetCorePost prog gEnv m0 os0 m os args rv m' os') :
    ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ os'.strerrorBlk = os.strerrorBlk ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  rcases hpo.1 with ⟨⟨_, _, _, hos_s, _⟩, gw, hargs, _, heff⟩; rcases hp with ⟨_, _, gw0, hargs0, hst0, hgz0, _⟩
  rw [hargs] at hargs0; cases hargs0; injection hst0 with hgz_eq; rw [← hgz_eq] at hgz0
  have hgz_not := hslot.not_mem_of_some hgz0.choose_spec.1
  exact ⟨[], fun b => b = gw.gzBid, fun _ => False, fun b => gw.msg? = some b, heff, hos_s,
    fun x hx => ⟨fun ht => False.elim (touchesBlock_nil _ ht), fun heq => hgz_not (heq ▸ hx)⟩⟩

private theorem gz_resetCorePost_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzResetCorePost prog gEnv m0 os0 m0' os0' args rv m1 os') :
    GzResetCorePost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  rcases hpo with ⟨⟨⟨hret, hlib', hos_e, hos_s, hstk', hos_r, st, gw, hargs, hst, hfr, hinv', hfp, hnhl⟩, gw2, hargs2, hinv2, heff2⟩, hall⟩
  exact ⟨⟨⟨hret, hlib'.congr_blocks hblks, hos_e, hos_s, hstk'.congr_blocks_right hle hblks, hos_r, st, gw, hargs, hst,
      fun mb hmb => (hblks mb).trans (hfr mb hmb), GzStateInv.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hinv',
      hfp.congr_blocks_right hblks, NoHeapLeak.congr_blocks_right hblks hnhl⟩, gw2, hargs2,
      GzStateInv.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hinv2, heff2.post_ext hle hblks⟩,
    fun g ha hp hm h0 hp0 => let ⟨hi, he, h1, h2, h3, h4, h5⟩ := hall g ha hp hm h0 hp0
      ⟨GzStateInv.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hi, he.post_ext hle hblks,
       (readIntField?_congr_block prog.tags (hblks g.gzBid)).trans h1, (readNatField?_congr_block prog.tags (hblks g.gzBid)).trans h2,
       (readIntField?_congr_block prog.tags (hblks g.gzBid)).trans h3, (readIntField?_congr_block prog.tags (hblks g.gzBid)).trans h4,
       fun hs => (h5.1 hs).congr_block (hblks g.gzBid) rfl, fun hr => (h5.2 hr).congr_block (hblks g.gzBid)⟩⟩

private theorem gzResetPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : GzResetPre prog gEnv m0 os0 m_clean os args) :
    GzResetPre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, _, gw, rfl, rfl, hgz, hnd, hfresh, ⟨mode, size, want, fd_v, direct, level, strat, h1, h2, h3, h4, h5, h6, h7, hm, hw1, hw2, hsz, hdr, hdw, hst_r⟩,
    hpath, ⟨pblk, hpb, hpk, hpp, plen, hplen⟩, ⟨curErr, hce, hmsg⟩, hsz0, hszp⟩
  have hga := hslot.agree gw.gzBid (hslot.not_mem_of_some hgz.choose_spec.1); have hpa := hslot.agree gw.pathBid (hslot.not_mem_of_some hpb)
  refine ⟨hslot.libGlobalsOk hlib, .ptr gw.gzBid 0, gw, rfl, rfl, ⟨hgz.choose, hga.trans hgz.choose_spec.1, hgz.choose_spec.2⟩, hnd, hfresh,
    ⟨mode, size, want, fd_v, direct, level, strat, by rwa [readIntField?_congr_block prog.tags hga], by rwa [readNatField?_congr_block prog.tags hga],
      by rwa [readNatField?_congr_block prog.tags hga], by rwa [readIntField?_congr_block prog.tags hga], by rwa [readIntField?_congr_block prog.tags hga],
      by rwa [readIntField?_congr_block prog.tags hga], by rwa [readIntField?_congr_block prog.tags hga], hm, hw1, hw2, hsz, hdr, hdw,
      fun hr => let ⟨s, hs, hs0⟩ := hst_r hr; ⟨s, by rwa [readIntField?_congr_block prog.tags hga], hs0⟩⟩,
    by rwa [readField?_congr_block prog.tags hga], ⟨pblk, hpa.trans hpb, hpk, hpp, plen, by rwa [strlenAt_of_blocks_eq hpa]⟩,
    ⟨curErr, by rwa [readIntField?_congr_block prog.tags hga], ?_⟩, (fun h0 => hsz0 (by rwa [readNatField?_congr_block prog.tags hga] at h0)),
    fun sz hsz_m hpos => hslot.mono_gzStateInv (hszp sz (by rwa [readNatField?_congr_block prog.tags hga] at hsz_m) hpos)⟩
  cases hmg : gw.msg? with
  | none => rw [hmg] at hmsg; exact hmsg.imp (fun hn => by rwa [readField?_congr_block prog.tags hga]) (fun ⟨hm4, mp, hmp, ⟨mb0, mo0, ml0, heq, hsl0⟩⟩ => ⟨hm4, mp, by rwa [readField?_congr_block prog.tags hga], mb0, mo0, ml0, heq, by rwa [strlenAt_of_blocks_eq (hslot.agree mb0 (hslot.not_mem_of_some (strlenAt_spec hsl0).choose_spec.1))]⟩)
  | some mb => rw [hmg] at hmsg; obtain ⟨hne4, hmf, mblk, hmb, hmk, hmp, ml, hml⟩ := hmsg; have hma := hslot.agree mb (hslot.not_mem_of_some hmb)
               exact ⟨hne4, by rwa [readField?_congr_block prog.tags hga], mblk, hma.trans hmb, hmk, hmp, ml, by rwa [strlenAt_of_blocks_eq hma]⟩

private theorem gz_resetCorePost_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzResetPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzResetCorePost prog gEnv m0 os0 m os args rv m_after os') :
    GzResetCorePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpo with ⟨⟨⟨rfl, hlib', hos_e, hos_s, hstk', hos_r, _, gw, hargs, rfl, hfr, hinv', hfp, hnhl⟩, gw2, hargs2, hinv2, heff2⟩, hall⟩
  refine ⟨⟨⟨rfl, hslot.drop_libGlobalsOk hp.1 hlib', hos_e, hos_s, hslot.drop_stackPostPreserved hstk', hos_r, .ptr gw.gzBid 0, gw, hargs, rfl,
    (fun mb hmb => if hm : mb ∈ bs then dropBlks_blocks_mem _ _ hm else (dropBlks_blocks_not_mem _ _ hm).trans (hfr mb hmb)),
    hslot.drop_gzStateInv hstk hinv', hslot.drop_framePreserved hfp, hslot.drop_noHeapLeak hnhl⟩, gw2, hargs2, hslot.drop_gzStateInv hstk hinv2, heff2.post_drop_no_stack_freed hslot⟩,
   fun g ha hpath hm h0 hp0 => ?_⟩
  obtain ⟨_, _, gw0, hargs0, rfl, hgz0, _⟩ := hp
  rw [ha] at hargs0; injection hargs0 with hpeq0; injection hpeq0 with hgb_eq; rw [← hgb_eq] at hgz0
  have hga := hslot.agree g.gzBid (hslot.not_mem_of_some hgz0.choose_spec.1)
  obtain ⟨hi, he, h1, h2, h3, h4, h5⟩ := hall g ha (by rwa [readField?_congr_block prog.tags hga])
    (by unfold GzMsgMatch at hm ⊢; cases hmg : g.msg? with
        | none => rw [hmg] at hm; dsimp only at hm; exact hm.imp (fun hn => by rwa [readField?_congr_block prog.tags hga]) (fun he4 => by rwa [readIntField?_congr_block prog.tags hga])
        | some mb => rw [hmg] at hm; dsimp only at hm; exact ⟨by rw [readIntField?_congr_block prog.tags hga]; exact hm.1, by rw [readField?_congr_block prog.tags hga]; exact hm.2⟩)
    (fun hz => h0 (by rwa [readNatField?_congr_block prog.tags hga] at hz))
    (fun sz hsz hpos => hslot.mono_gzStateInv (hp0 sz (by rwa [readNatField?_congr_block prog.tags hga] at hsz) hpos))
  have hgd : (dropBlks m_after bs).blocks g.gzBid = m_after.blocks g.gzBid :=
    dropBlks_blocks_not_mem _ _ (hslot.drop_blocks_eq_of_nonStack hstk (hi.owned_heap g.gzBid (by simp [GzWitness.ownedList])).choose_spec.1 (by rw [(hi.owned_heap g.gzBid (by simp [GzWitness.ownedList])).choose_spec.2.1]; decide)).1
  exact ⟨hslot.drop_gzStateInv hstk hi, he.post_drop_no_stack_freed hslot, (readIntField?_congr_block prog.tags hgd).trans h1, (readNatField?_congr_block prog.tags hgd).trans h2,
    (readIntField?_congr_block prog.tags hgd).trans h3, (readIntField?_congr_block prog.tags hgd).trans h4,
    fun hs => (h5.1 (hs.congr_block hga rfl)).congr_block hgd rfl, fun hr => (h5.2 (hr.congr_block hga)).congr_block hgd⟩

noncomputable def gz_resetCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gz_reset (GzResetPre prog gEnv m0 os0) (GzResetCorePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_osLocalEffect (SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) (gz_errorCoreSpec h userExt).spec)
    gzlibTU_fn_gz_reset gzResetAnn (GzResetPre prog gEnv m0 os0) (GzResetCorePost prog gEnv m0 os0) h.prog_fns_gz_reset (erase_annotateCStmt {} _)
    gz_reset_params_scalar (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1.1⟩) (fun hp => hp.1)
    gz_resetCorePost_eff gz_resetCorePost_post_ext gzResetPre_mono gz_resetCorePost_post_drop (gz_reset_vcFn h userExt)

theorem coerceCallArgs_gz_reset {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (gzBid : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (gz_resetCoreSpec h userExt).spec.paramTys (gz_resetCoreSpec h userExt).spec.variadic
      [(.ptr gzBid 0, stateTy)] = some [.ptr gzBid 0] := by
  rw [(gz_resetCoreSpec h userExt).paramTys_eq, (gz_resetCoreSpec h userExt).variadic_eq]; rfl

private theorem gz_resetPost_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId)
    (h1 : m_clean.nextBlock ≤ m.nextBlock) (h2 : ∀ b ∈ bs, m_clean.blocks b = none)
    (h3 : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) (h4 : ∀ b ∈ bs, b < m.nextBlock)
    (h5 : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hp : GzResetPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzResetPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzResetPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpo with ⟨⟨rfl, hlib', hos_e, hos_s, hstk', hos_r, _, gw, hargs, rfl, hfr, hinv', hfp, hnhl⟩, gw2, hargs2, hinv2, heff2⟩
  let hslot : StackSlotExt bs m_clean m := ⟨h1, h2, h3, h4, h5⟩
  have hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0 :=
    fun x _ b0 hb hk => (hstk'.2 x b0 hb hk).1 id
  exact ⟨⟨rfl, hslot.drop_libGlobalsOk hp.1 hlib', hos_e, hos_s, hslot.drop_stackPostPreserved hstk', hos_r, .ptr gw.gzBid 0, gw, hargs, rfl,
    (fun mb hmb => if hm : mb ∈ bs then dropBlks_blocks_mem _ _ hm else (dropBlks_blocks_not_mem _ _ hm).trans (hfr mb hmb)),
    hslot.drop_gzStateInv hstk hinv', hslot.drop_framePreserved hfp, hslot.drop_noHeapLeak hnhl⟩, gw2, hargs2, hslot.drop_gzStateInv hstk hinv2, heff2.post_drop_no_stack_freed hslot⟩

noncomputable def gz_resetSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gz_reset (GzResetPre prog gEnv m0 os0) (FrozenGzResetPost prog gEnv m0 os0) :=
  (gz_resetCoreSpec h userExt).weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (post_stack_of_preserve fun hpo => ⟨hpo.1.2.2.2.2.1.1, fun b blk hb hk => (hpo.1.2.2.2.2.1.2 b blk hb hk).1 id⟩)
    gz_resetPost_post_drop

/-! ## 2. VCGen Helpers & `GzFile` Combinators -/

theorem vcBinary_ptr_eq_null {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {v : Val} {ty : CTy}
    (hptr : ty.isPtr = true) {b : Bool} (hb : vcPtrEqBool? v (.int .i32 0) = some b) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if b then 1 else 0)) (.int .i32)) : vcBinary cfg tags m .eq v ty (.int .i32 0) (.int .i32) K := by
  have hni : ty.intKind? = none := by unfold CTy.isPtr CTy.intKind? at *; cases hu : ty.unqual <;> simp [hu] at hptr ⊢
  unfold vcBinary; rw [hni, hptr, hb]
  cases v <;> exact hk

theorem vcBinary_ptr_ne_null {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {v : Val} {ty : CTy}
    (hptr : ty.isPtr = true) {b : Bool} (hb : vcPtrEqBool? v (.int .i32 0) = some b) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if !b then 1 else 0)) (.int .i32)) : vcBinary cfg tags m .ne v ty (.int .i32 0) (.int .i32) K := by
  have hni : ty.intKind? = none := by unfold CTy.isPtr CTy.intKind? at *; cases hu : ty.unqual <;> simp [hu] at hptr ⊢
  unfold vcBinary; rw [hni, hptr, hb]
  cases v <;> exact hk

theorem vcStmt_if_logAnd_pure {strict : Bool} {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {kNorm kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop} {kg : String → SymState → Prop}
    {s : SymState} {l r : CExpr} {t : AnnStmt} {f? : Option AnnStmt} {P Q : Bool}
    (hl : vcExprR prog cfg contracts baseEnv s [] [] l (fun v _ s1 _ _ => v = .int .i32 (if P then 1 else 0) ∧ s1 = s))
    (hr : P = true → vcExprR prog cfg contracts baseEnv s [] [] r (fun v _ s1 _ _ => v = .int .i32 (if Q then 1 else 0) ∧ s1 = s))
    (ht : P = true → Q = true → vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } s t)
    (hf : (P = false ∨ Q = false) → Option.casesOn f? (kNorm s) (fun f => vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } s f)) :
    vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } s (.ifStmt (.logAnd l r) t f?) := by
  unfold vcStmtGen; unfold vcExprR; refine vcExprR_mono (fun v _ s1 _ _ ⟨hv, hs1⟩ => ?_) hl; subst hv; subst hs1
  cases P
  · apply vcBranch_int_eq_zero rfl; apply vcBranch_int_eq_zero rfl; cases f? <;> exact hf (Or.inl rfl)
  · apply vcBranch_int_ne_zero (by decide); refine vcExprR_mono (fun v2 _ s2 _ _ ⟨hv2, hs2⟩ => ?_) (hr rfl); subst hv2; subst hs2
    cases Q
    · apply vcBranch_int_eq_zero rfl; apply vcBranch_int_eq_zero rfl; cases f? <;> exact hf (Or.inr rfl)
    · apply vcBranch_int_ne_zero (by decide); apply vcBranch_int_ne_zero (by decide); exact ht rfl rfl

theorem vcStmt_if_logOr_pure {strict : Bool} {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {kNorm kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop} {kg : String → SymState → Prop}
    {s : SymState} {l r : CExpr} {t : AnnStmt} {f? : Option AnnStmt} {P Q : Bool}
    (hl : vcExprR prog cfg contracts baseEnv s [] [] l (fun v _ s1 _ _ => v = .int .i32 (if P then 1 else 0) ∧ s1 = s))
    (hr : P = false → vcExprR prog cfg contracts baseEnv s [] [] r (fun v _ s1 _ _ => v = .int .i32 (if Q then 1 else 0) ∧ s1 = s))
    (ht : (P = true ∨ Q = true) → vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } s t)
    (hf : P = false → Q = false → Option.casesOn f? (kNorm s) (fun f => vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } s f)) :
    vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } s (.ifStmt (.logOr l r) t f?) := by
  unfold vcStmtGen; unfold vcExprR; refine vcExprR_mono (fun v _ s1 _ _ ⟨hv, hs1⟩ => ?_) hl; subst hv; subst hs1
  cases P
  · apply vcBranch_int_eq_zero rfl; refine vcExprR_mono (fun v2 _ s2 _ _ ⟨hv2, hs2⟩ => ?_) (hr rfl); subst hv2; subst hs2
    cases Q
    · apply vcBranch_int_eq_zero rfl; apply vcBranch_int_eq_zero rfl; cases f? <;> exact hf rfl rfl
    · apply vcBranch_int_ne_zero (by decide); apply vcBranch_int_ne_zero (by decide); exact ht (Or.inr rfl)
  · apply vcBranch_int_ne_zero (by decide); apply vcBranch_int_ne_zero (by decide); exact ht (Or.inl rfl)

theorem vcStmt_if_bad_mode {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {kNorm kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop} {kg : String → SymState → Prop}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {gb : BlockId} {vals : FieldVals} {mode : Int} {t : AnnStmt}
    (h : InitLibzAllProps prog gEnv m0 os0) (hx : r.lookup "state" = some (.ptr gb 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hsat : StructAt prog.tags m gb 0 gzStateSchema true vals) (hv : vals "mode" = some (.int .i32 (BitVec.ofInt 32 mode)))
    (hmode : mode = 7247 ∨ mode = 31153) (hk : kNorm { regs := r, stack := stk, mem := m, os := os }) :
    vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } { regs := r, stack := stk, mem := m, os := os }
      (.ifStmt (.logAnd (.binary .ne (.arrow (.var "state") "mode") (.lit 7247))
        (.binary .ne (.arrow (.var "state") "mode") (.lit 31153))) t none) := by
  refine vcStmt_if_logAnd_pure (P := decide (mode ≠ 7247)) (Q := decide (mode ≠ 31153))
    (by unfold vcExprR; refine vcExprR_arrow_gzState h hx (by decide) hsat (by gz_schema_field_tac) (by decide) (fun _ hp => by cases hp) hv ?_
        unfold vcExprR; refine vcBinary_i32_ne ?_; exact ⟨by rcases hmode with rfl | rfl <;> decide, rfl⟩)
    (fun _ => by unfold vcExprR; refine vcExprR_arrow_gzState h hx (by decide) hsat (by gz_schema_field_tac) (by decide) (fun _ hp => by cases hp) hv ?_
                 unfold vcExprR; refine vcBinary_i32_ne ?_; exact ⟨by rcases hmode with rfl | rfl <;> decide, rfl⟩)
    (fun h1 h2 => False.elim (by simp only [decide_eq_true_eq] at h1 h2; rcases hmode with rfl | rfl <;> omega))
    (fun _ => hk)

theorem vcBinary_i64_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .i64) (ht2 : t2.intKind? = some .i64) {a b : BitVec 64} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i64 a) t1 (.int .i64 b) t2 K := by
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold vcIntBinOp; gz_int_dsimp; simp only [BitVec.ofInt_toInt]; exact ⟨trivial, hk⟩)

theorem vcBinary_i64_addsub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp} (hop : op = .add ∨ op = .sub)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .i64) (ht2 : t2.intKind? = some .i64) {a b : BitVec 64}
    (hin : IntKind.i64.inRange (if op = .add then a.toInt + b.toInt else a.toInt - b.toInt) = true) {K : Val → CTy → Prop}
    (hk : K (.int .i64 (if op = .add then a + b else a - b)) (.int .i64)) :
    vcBinary cfg tags m op (.int .i64 a) t1 (.int .i64 b) t2 K := by
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  rcases hop with rfl | rfl <;>
    (unfold vcIntBinOp; gz_int_dsimp
     simp only [BitVec.ofInt_toInt, reduceCtorEq, ↓reduceIte] at hin hk ⊢; exact ⟨fun _ => hin, hk⟩)

/-! ## 3. Shared Public-API Helpers (`GzFilePre`/`Mut`, `gzStateInv_of_gz_mut`) -/

theorem gzWitness_eq_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw1 gw2 : GzWitness}
    (hbid : gw1.gzBid = gw2.gzBid) (h1 : GzStateInv tags gEnv m gw1) (h2 : GzStateInv tags gEnv m gw2) : gw1 = gw2 := by
  have hmsg : ∀ gw, GzStateInv tags gEnv m gw → GzMsgMatch tags m gw := fun gw hg => by
    unfold GzMsgMatch; cases hmg : gw.msg? with
    | none => have hm := hg.2.2.2.1; rw [hmg] at hm; exact Or.inl hm
    | some mb =>
      have hm := hg.2.2.2.1; rw [hmg] at hm; obtain ⟨_, _, _, hmf⟩ := hm
      rcases hg.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, err, _, _, _, _, _, _, _, _, _, _, _, _, herr_f, _, _, _, hne4, _⟩
      exact ⟨by rw [herr_f]; intro h; cases h; exact hne4.1 (by simp [hmg]) rfl, hmf⟩
  have hsz0 : ∀ gw, GzStateInv tags gEnv m gw → readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 → gw.in? = none ∧ gw.out? = none ∧ gw.stream? = none := by
    intro gw hg h0; rcases hg.2.2.2.2 with ⟨_, _, sz, _, _, _, _, _, _, _, _, _, _, _, _, hsz, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsz0_i, _, _⟩
    rw [h0] at hsz; cases hsz; exact ⟨(hsz0_i rfl).1, (hsz0_i rfl).2.1, (hsz0_i rfl).2.2.1⟩
  rcases h1.2.2.2.2 with ⟨_, _, sz, _, _, _, _, _, _, _, _, _, _, _, _, hsz, _⟩
  exact gzWitness_unique_of_mem hbid h1.2.2.1.choose_spec.2.2 h2.2.2.1.choose_spec.2.2 (hmsg gw1 h1) (hmsg gw2 h2)
    (hsz0 gw1 h1) (hsz0 gw2 h2) (fun _ _ _ => h1) (fun _ _ _ => h2) ⟨sz, hsz⟩

/-- Removing a gzip witness preserves every old block outside its freed allocation list. -/
theorem owned_after_remove_gz {streams : List ((BlockId × Int64) × StreamWit)}
    {gzFiles : List GzWitness} {target : GzWitness} {tags : TypeEnv} {env : Env} {m m' : Mem}
    (valid : ∀ g ∈ gzFiles, GzStateInv tags env m g) (targetValid : GzStateInv tags env m target)
    (gone : ∀ b ∈ target.ownedList, m'.blocks b = none) {b : BlockId}
    (old : b ∈ allOwnedList streams gzFiles) :
    m'.blocks b = none ∨ b ∈ allOwnedList streams (gzFiles.filter (fun g => g.gzBid != target.gzBid)) := by
  rcases List.mem_append.mp old with hs | hg
  · exact Or.inr (List.mem_append_left _ hs)
  obtain ⟨g, hg, howned⟩ := List.mem_flatMap.mp hg
  by_cases same : g.gzBid = target.gzBid
  · have eq := gzWitness_eq_of_inv same (valid g hg) targetValid
    exact Or.inl (gone _ (eq ▸ howned))
  · exact Or.inr (mem_allOwnedList_of_gz (List.mem_filter.mpr ⟨hg, by simpa using same⟩) howned)

theorem gzStateInv_to_gzResetPre {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState} {gw : GzWitness}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv : GzStateInv prog.tags gEnv m gw) (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList) :
    GzResetPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] := by
  have hinv0 := hinv
  rcases hinv with ⟨hnd, hgz, ⟨plen, ⟨pblk, hpb, hpk, hpp, _, _⟩, hplen, hpath_f⟩, hmsg_f,
    mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  refine ⟨hlib, .ptr gw.gzBid 0, gw, rfl, rfl, hgz, hnd, hfresh,
    ⟨mode, size, want, fd, direct, level, strat, f1, f3, f4, f2, f5, f8, f9, b1, b3, b4, b5,
      (fun hm_r => by rcases Nat.eq_zero_or_pos size with rfl | hpos; exact (hsz0 rfl).2.2.2.2.2.2.1 hm_r; exact (hread ⟨hpos, hm_r⟩).1),
      (fun hm_w => by rcases Nat.eq_zero_or_pos size with rfl | hpos; exact (hsz0 rfl).2.2.2.2.2.2.2 hm_w; exact (hwrite ⟨hpos, hm_w⟩).1),
      (fun hm_r => let ⟨_, _, st, _, _, _, hst, _, hst0, _⟩ := hmr hm_r; ⟨st, hst, hst0⟩)⟩,
    hpath_f, ⟨pblk, hpb, hpk, hpp, plen, hplen⟩, ⟨err, f11, ?_⟩,
    (fun h0 => by rw [h0] at f3; cases f3; exact ⟨(hsz0 rfl).1, (hsz0 rfl).2.1, (hsz0 rfl).2.2.1⟩),
    fun _ _ _ => hinv0⟩
  cases hmg : gw.msg? with
  | none => rw [hmg] at hmsg_f; exact Or.inl hmsg_f
  | some mb => rw [hmg] at hmsg_f; obtain ⟨mlen, ⟨mblk, hmb, hmk, hmp, _, _⟩, hmlen, hmf⟩ := hmsg_f
               exact ⟨b2.1 (by simp [hmg]), hmf, mblk, hmb, hmk, hmp, mlen, hmlen⟩

theorem gzStateInv_of_gz_mut {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState} {gw : GzWitness}
    {mr : List (BlockId × Nat × Nat)} {clearMsg : Bool} {past' skip' err' xPos' : Int} {wantN xHaveN : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : GzStateInv prog.tags gEnv m gw) (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (heff : OSLocalEffect m m' os os' mr (fun _ => False) (fun _ => False) (fun b => clearMsg = true ∧ gw.msg? = some b))
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk) (honly : ∀ r ∈ mr, r.1 = gw.gzBid)
    (hdisj_fixed : ∀ r ∈ mr, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧ (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1))
    (hwant_f' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "want" = some wantN)
    (hpast_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "past" = some past')
    (hskip_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "skip" = some skip')
    (herr_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "err" = some err')
    (hxhave_f' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHaveN)
    (hxpos_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos')
    (heof_f' : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      ∃ eof', readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "eof" = some eof' ∧
        (eof' = 0 ∨ readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some eof'))
    (hmsg_ok : if clearMsg = true then readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some .null
      else (∀ r ∈ mr, r.2.2 ≤ 128 ∨ 136 ≤ r.2.1) ∧ (gw.msg?.isSome = true → err' ≠ -4))
    (hwant_lo' : 8 ≤ wantN) (hwant_hi' : wantN < 2 ^ 31)
    (hsize_or' : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz = 0 ∨ sz = wantN)
    (hbnds' : 0 ≤ skip' ∧ xPos' + skip' ≤ 2 ^ 63 - 1 ∧ 0 ≤ xPos' + (xHaveN : Int) ∧ xPos' + (xHaveN : Int) ≤ 2 ^ 63 - 1 ∧
      (readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 → 0 ≤ xPos'))
    (hsz0_ok : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 → xHaveN = 0 ∧ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hread_ok : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz → readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      ((∀ r ∈ mr, r.2.2 ≤ 144 ∨ 148 ≤ r.2.1) ∨ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) ∧
      xHaveN ≤ 2 * sz ∧ (xHaveN = 0 ∨ ∀ outBid outBlk, gw.out? = some outBid → m.blocks outBid = some outBlk →
        ∃ xOff, readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) ∧
          xOff + xHaveN ≤ 2 * sz ∧ ∀ j < xHaveN, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u))
    (hwrite_ok : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz → readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
      xHaveN = 0 ∧ (∀ r ∈ mr, r.2.2 ≤ 144 ∨ 148 ≤ r.2.1) ∧ (∀ r ∈ mr, r.2.2 ≤ 8 ∨ 16 ≤ r.2.1))
    (herr_rng' : -5 ≤ err' ∧ err' ≤ 0 := by decide) :
    GzStateInv prog.tags gEnv m' (if clearMsg then { gw with msg? := none } else gw) := by
  rcases hinv with ⟨hnd, ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, hpsz_m, hpal_m⟩, hplen_m, hpath_f⟩, hmsg_m,
    mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hgz_not_msg : ¬ (clearMsg = true ∧ gw.msg? = some gw.gzBid) := fun ⟨_, hm⟩ => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
  have hnt : ∀ x, x ≠ gw.gzBid → ¬ TouchesBlock mr x := fun x hne ⟨r, hr, hrx⟩ => hne (hrx.symm.trans (honly r hr))
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b := by
    intro b blk hmb hbk hbp
    have hng : b ≠ gw.gzBid := fun heq => by subst heq; rw [hgz_m] at hmb; cases hmb; rw [hgz_k] at hbk; cases hbk
    have hnf : ¬ (clearMsg = true ∧ gw.msg? = some b) := fun hf => by obtain ⟨_, hfb, hfk, _⟩ := heff.2.2.2.2.2.2.2.1 b hf; rw [hmb] at hfb; cases hfb; rw [hbk] at hfk; cases hfk
    have hne : b ≠ os.errnoBlk := fun heq => by subst heq; obtain ⟨_, heb, _, _, hep, _⟩ := hlib.2.2.errnoValid; rw [heb] at hmb; cases hmb; rw [hep] at hbp; cases hbp
    exact heff.2.2.2.2.1 b (by simp [hmb]) (hnt b hng) id hnf hne (fun _ => hstr_eq)
  have hgz_blk' : HeapRwBlock m' gw.gzBid 248 8 := by
    by_cases htb : TouchesBlock mr gw.gzBid
    · obtain ⟨blk', hb', hm', _⟩ := heff.2.2.2.2.2.1 gw.gzBid gzBlk hgz_m hgz_ne_err (Or.inl htb) hgz_not_msg (fun _ => hstr_eq)
      exact ⟨blk', hb', hm'.2.2.2.1.trans hgz_k, hm'.2.2.1.trans hgz_p, hm'.1.symm ▸ hgz_sz, hm'.2.1.symm ▸ hgz_al⟩
    · exact ⟨gzBlk, (heff.2.2.2.2.1 gw.gzBid (by simp [hgz_m]) htb id hgz_not_msg hgz_ne_err (fun _ => hstr_eq)).trans hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩
  have hpres_gz : ∀ (fld : String) (fd : FieldDesc), gzStateSchema.field? fld = some fd →
      (∀ r ∈ mr, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) → readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun _ _ hf hd => readField?_gz_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) hf (fun r hr _ => hd r hr)
  have hst_pres : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd →
      (∀ r ∈ mr, r.2.2 ≤ 136 + fd.off ∨ 136 + fd.off + fd.sz ≤ r.2.1) → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun _ _ hf hd => readField?_strm_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) hf (fun r hr _ => hd r hr)
  have hother_pres : ∀ b, b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? → (m.blocks b).isSome = true → m'.blocks b = m.blocks b := fun b hb hbm => by
    obtain ⟨hmg, hng, hnm⟩ := gw_owned_other_ne hnd hb
    exact heff.2.2.2.2.1 b hbm (hnt b hng) id (fun ⟨_, h⟩ => hnm h) (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh b hmg).2) (fun _ => hstr_eq)
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hpath_not_msg : ¬ (clearMsg = true ∧ gw.msg? = some gw.pathBid) := fun ⟨_, hm⟩ => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp)
  have hpb_eq : m'.blocks gw.pathBid = m.blocks gw.pathBid :=
    heff.2.2.2.2.1 gw.pathBid (by simp [hpb_m]) (hnt _ hpath_ne_gz) id hpath_not_msg (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.pathBid (by simp [GzWitness.ownedList])).2) (fun _ => hstr_eq)
  have hpath_f' : readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    rw [hpres_gz "path" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact hpath_f
  let gw' : GzWitness := { gw with msg? := if clearMsg then none else gw.msg? }
  have hgw'_eq : (if clearMsg then { gw with msg? := none } else gw) = gw' := by cases clearMsg <;> cases gw <;> rfl
  rw [hgw'_eq]
  have hnd' : gw'.ownedList.Nodup := by rw [← hgw'_eq]; cases clearMsg; exact hnd; exact gw_nodup_clear_msg hnd
  have hmsg' : match gw'.msg? with
      | none => readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some .null
      | some mb => ∃ mlen, HeapRwBlock m' mb (mlen + 1) 1 ∧ m'.strlenAt mb 0 = some mlen ∧ readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0) := by
    dsimp only [gw']; cases clearMsg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmsg_ok ⊢
      cases hmg : gw.msg? with
      | none => rw [hmg] at hmsg_m; rw [hpres_gz "msg" _ (by gz_schema_field_tac) (fun r hr => by have := hmsg_ok.1 r hr; dsimp only; omega)]; exact hmsg_m
      | some mb =>
        rw [hmg] at hmsg_m; obtain ⟨mlen, ⟨mblk, hmb, hmk, hmp, hmsz, hmal⟩, hmlen, hmf⟩ := hmsg_m
        have hmb_ng : mb ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
        have hmb_eq : m'.blocks mb = m.blocks mb := heff.2.2.2.2.1 mb (by simp [hmb]) (hnt mb hmb_ng) id (fun ⟨hc, _⟩ => by cases hc) (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh mb (by simp [GzWitness.ownedList, hmg])).2) (fun _ => hstr_eq)
        exact ⟨mlen, ⟨mblk, hmb_eq.trans hmb, hmk, hmp, hmsz, hmal⟩, by rwa [strlenAt_of_blocks_eq hmb_eq], by rw [hpres_gz "msg" _ (by gz_schema_field_tac) (fun r hr => by have := hmsg_ok.1 r hr; dsimp only; omega)]; exact hmf⟩
    · simp only [↓reduceIte] at hmsg_ok ⊢; exact hmsg_ok
  refine ⟨hnd', hgz_blk', ⟨plen, ⟨pblk, hpb_eq.trans hpb_m, hpk_m, hpp_m, hpsz_m, hpal_m⟩, by rwa [strlenAt_of_blocks_eq hpb_eq], hpath_f'⟩, hmsg',
    mode, fd, size, wantN, direct, again, past', level, strat, skip', err', xHaveN, xPos',
    ?_, ?_, ?_, hwant_f', ?_, ?_, hpast_f', ?_, ?_, hskip_f', herr_f', hxhave_f', hxpos_f',
    b1, ?_, hwant_lo', hwant_hi', hsize_or' size f3, hbnds'.1, hbnds'.2.1, hbnds'.2.2.1, hbnds'.2.2.2.1, fun hm_w => hbnds'.2.2.2.2 (hm_w ▸ f1), ?_, ?_, ?_, ?_, ?_⟩
  · unfold readIntField?; rw [hpres_gz "mode" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f1
  · unfold readIntField?; rw [hpres_gz "fd" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f2
  · unfold readNatField?; rw [hpres_gz "size" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f3
  · unfold readIntField?; rw [hpres_gz "direct" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact f5
  · unfold readIntField?; rw [hpres_gz "again" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact f6
  · unfold readIntField?; rw [hpres_gz "level" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.1; dsimp only; omega)]; exact f8
  · unfold readIntField?; rw [hpres_gz "strategy" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.1; dsimp only; omega)]; exact f9
  · dsimp only [gw']; refine ⟨?_, herr_rng'⟩; cases clearMsg; simpa using hmsg_ok.2; simp
  · intro hm_r
    obtain ⟨junk, how, start, eof0, hj, hh, hst, heof0, hst0, hjb, hs0h, hsph, hhow1_0, heof_ag0⟩ := hmr hm_r
    obtain ⟨eof', heof', heof_or⟩ := heof_f' (hm_r ▸ f1)
    have hreach : (how = 1 → readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) ∧
        (eof' ≠ 0 → again = 0 ∨ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) := by
      rcases Nat.eq_zero_or_pos size with rfl | hsz_pos
      · have hav0 := (hsz0_ok f3).2
        exact ⟨fun _ => hav0, fun _ => Or.inr hav0⟩
      · rcases (hread_ok size f3 hsz_pos (hm_r ▸ f1)).1 with hav_disj | hav0
        · have hav_eq : readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
              readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" := by
            unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]
          refine ⟨fun hh1 => by rw [hav_eq]; exact hhow1_0 hh1, fun hne => ?_⟩
          rcases heof_or with rfl | he_eq
          · exact False.elim (hne rfl)
          · rw [heof0] at he_eq; cases he_eq
            exact (heof_ag0 hne).imp id fun ha0 => by rwa [hav_eq]
        · exact ⟨fun _ => hav0, fun _ => Or.inr hav0⟩
    refine ⟨junk, how, start, eof', ?_, ?_, ?_, heof', hst0, hjb, hs0h, hsph, hreach.1, hreach.2⟩
    · unfold readIntField?; rw [hpres_gz "junk" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hj
    · unfold readIntField?; rw [hpres_gz "how" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hh
    · unfold readIntField?; rw [hpres_gz "start" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hst
  · intro hm_w; obtain ⟨rst, hrst⟩ := hmw hm_w; refine ⟨rst, ?_⟩
    unfold readIntField?; rw [hpres_gz "reset" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.1; dsimp only; omega)]; exact hrst
  · intro hsz; subst hsz; obtain ⟨h1, h2, h3, _, h5, _, h7, h8⟩ := hsz0 rfl; obtain ⟨hxh0, hav0⟩ := hsz0_ok f3
    exact ⟨h1, h2, h3, hxh0, h5, hav0, h7, h8⟩
  · rintro ⟨hsz_pos, hm_r⟩
    obtain ⟨hd_b, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f,
      hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f, hiw, hacc, hhead, ⟨smsg, hsmsg_f, hsmsg_ok⟩, ⟨nextIn, availIn, hni_f, havi_f, hni_ok⟩, _⟩ := hread ⟨hsz_pos, hm_r⟩
    obtain ⟨hav_ok, hxh_le, hxh_next⟩ := hread_ok size f3 hsz_pos (hm_r ▸ f1)
    have hin_eq' := hother_pres inBid (by rw [hinw]; simp) (by simp [hin_m])
    have hout_eq' := hother_pres outBid (by rw [houtw]; simp) (by simp [hout_m])
    have hiw_eq' : ∀ b ∈ iw.ownedList, m'.blocks b = m.blocks b := fun b hb => hother_pres b (by rw [hstrw]; simp [GzWitness.streamOwnedList, hb]) (by obtain ⟨_, hbi, _, _⟩ := hiw.owned_heap b hb; simp [hbi])
    have hst_hi : ∀ fld fd, zStreamSchema.field? fld = some fd → 12 ≤ fd.off → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
      fun _ _ hf h12 => hst_pres _ _ hf (fun r hr => by have := (hdisj_fixed r hr).2.2.2.2; have hlt := ((zStreamLayoutOK_of_init h).fieldMeta (StructSchema.field?_mem hf).1).2.1; dsimp only [zStreamSchema] at hlt; omega)
    refine ⟨hd_b, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw, hin_eq'.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
      by rw [hpres_gz "in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hin_f,
      hout_eq'.trans hout_m, hout_k, hout_p, hout_sz, hout_al,
      by rw [hpres_gz "out" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hout_f,
      InflateStateInv.congr_blocks rfl hiw_eq'
        ⟨hst_hi "state" _ (by gz_schema_field_tac) (by decide), hst_hi "zalloc" _ (by gz_schema_field_tac) (by decide),
         hst_hi "zfree" _ (by gz_schema_field_tac) (by decide), hst_hi "opaque" _ (by gz_schema_field_tac) (by decide)⟩ hroG hiw,
      ⟨let ⟨a, ha⟩ := hacc.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_out" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "adler" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.2; ⟨a, by unfold readIntField?; rw [hst_hi "data_type" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩⟩,
      by rw [readField?_congr_block prog.tags (hiw_eq' iw.stBid (List.Mem.head _))]; exact hhead,
      ⟨smsg, by rw [hst_hi "msg" _ (by gz_schema_field_tac) (by decide)]; exact hsmsg_f,
        hsmsg_ok.imp id fun ⟨mb, mblk, heq, hbm, hbk, hbp, ml, hml⟩ => ⟨mb, mblk, heq, (hroG mb mblk hbm hbk hbp).trans hbm, hbk, hbp, ml, by rwa [strlenAt_of_blocks_eq (hroG mb mblk hbm hbk hbp)]⟩⟩,
      ?_, fun _ => ⟨hxh_le, hxh_next.imp id fun hx => hx outBid outBlk houtw hout_m⟩⟩
    · have hni' : readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn := by
        rw [hst_pres "next_in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.1; dsimp only; omega)]; exact hni_f
      rcases hav_ok with hav_disj | hav0
      · exact ⟨nextIn, availIn, hni', by unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]; exact havi_f, hni_ok⟩
      · exact ⟨nextIn, 0, hni', hav0, Or.inl ⟨rfl, hni_ok.elim And.right fun ⟨o, heq, hle, _⟩ => Or.inr ⟨o, by omega, heq⟩⟩⟩
  · rintro ⟨hsz_pos, hm_w⟩
    obtain ⟨hd_b, _, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, hwi, hdir1, hdir0⟩ := hwrite ⟨hsz_pos, hm_w⟩
    obtain ⟨hxh0, hav_disj, hxn_disj⟩ := hwrite_ok size f3 hsz_pos (hm_w ▸ f1)
    have hin_eq' := hother_pres inBid (by rw [hinw]; simp) (by simp [hin_m])
    have hst_hi : ∀ fld fd, zStreamSchema.field? fld = some fd → 12 ≤ fd.off → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
      fun _ _ hf h12 => hst_pres _ _ hf (fun r hr => by have := (hdisj_fixed r hr).2.2.2.2; have hlt := ((zStreamLayoutOK_of_init h).fieldMeta (StructSchema.field?_mem hf).1).2.1; dsimp only [zStreamSchema] at hlt; omega)
    refine ⟨hd_b, hxh0, inBid, inBlk, hinw, hin_eq'.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
      by rw [hpres_gz "in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hin_f,
      fun _ => let ⟨ni, avi, hni, havi, hok⟩ := hwi rfl; ⟨ni, avi,
        by rw [hst_pres "next_in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.1; dsimp only; omega)]; exact hni,
        by unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]; exact havi, hok⟩,
      fun hd1 => hdir1 hd1, fun hd0 => ?_⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f, hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytes, hslk_d⟩ := hdir0 hd0
    have hout_eq' := hother_pres outBid (by rw [houtw]; simp) (by simp [hout_m])
    have hdw_eq' : ∀ b ∈ dw.ownedList, m'.blocks b = m.blocks b := fun b hb => hother_pres b (by rw [hstrw]; simp [GzWitness.streamOwnedList, hb]) (by obtain ⟨_, hbd, _, _⟩ := hdw.owned_heap b hb; simp [hbd])
    have hxnext' : readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) := by
      rw [readField?_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide)
        (fun r hr _ => by have := hxn_disj r hr; have hv8 : (Int64.ofInt ((0 : Int64).toInt + (8 : Nat))).toInt.toNat = 8 := rfl; rw [hv8, sizeofTy_ptr]; omega)]; exact hxnext
    exact ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_eq'.trans hout_m, hout_k, hout_p, hout_sz, hout_al,
      by rw [hpres_gz "out" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hout_f,
      DeflateStateInv.congr_blocks hdw_eq'
        ⟨hst_hi "state" _ (by gz_schema_field_tac) (by decide), hst_hi "zalloc" _ (by gz_schema_field_tac) (by decide),
         hst_hi "zfree" _ (by gz_schema_field_tac) (by decide), hst_hi "opaque" _ (by gz_schema_field_tac) (by decide),
         hst_hi "adler" _ (by gz_schema_field_tac) (by decide)⟩ hdw,
      by rw [readField?_congr_block prog.tags (hdw_eq' dw.stBid (.head _))]; exact hgzhd,
      ⟨wrap_v, by rw [readIntField?_congr_block prog.tags (hdw_eq' dw.stBid (.head _))]; exact hwrap_f, hwrap_nz⟩,
      ⟨let ⟨a, ha⟩ := hacc.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_out" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "adler" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.2; ⟨a, by unfold readIntField?; rw [hst_hi "data_type" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩⟩,
      hxnext', by rw [hst_hi "next_out" _ (by gz_schema_field_tac) (by decide)]; exact hno,
      by unfold readNatField?; rw [hst_hi "avail_out" _ (by gz_schema_field_tac) (by decide)]; exact havo, hle1, hle2, hbytes, hslk_d.congr_block (hdw_eq' dw.stBid (.head _))⟩

def GzFilePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (extra : List Val → Prop) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧ ∃ file rest, args = file :: rest ∧ extra rest ∧
    (file = .null ∨ ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧ GzStateInv prog.tags gEnv m gw ∧ HeapBlocksFreshFromLib m0 os0 gw.ownedList)

theorem GzFilePre.mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 os : OSState} {extra : List Val → Prop} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzFilePre prog gEnv m0 os0 extra m_clean os args) : GzFilePre prog gEnv m0 os0 extra m os args := by
  rcases hp with ⟨hlib, file, rest, rfl, hex, hfile⟩
  exact ⟨hslot.libGlobalsOk hlib, file, rest, rfl, hex, hfile.imp id fun ⟨gw, hf, hi, hfr⟩ => ⟨gw, hf, hslot.mono_gzStateInv hi, hfr⟩⟩

theorem ZlibInv.toGzFilePre {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState} {v : ClientView} {owned : BlockSet}
    {extra : List Val → Prop} {file : Val} {rest : List Val}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) (hrdy : GzReady v file) (hex : extra rest) :
    GzFilePre prog gEnv m0 os0 extra m os (file :: rest) := by
  refine ⟨hInv.toLibGlobalsOk, file, rest, rfl, hex, ?_⟩
  rcases hrdy with rfl | ⟨⟨gb, rfl⟩, ⟨gb', hpb, hhas⟩⟩
  · exact Or.inl rfl
  · injection hpb with hgb; subst hgb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hinv, _, hfr⟩ := hInv.lookup_gz hhas
    exact Or.inr ⟨gw, hbid ▸ rfl, hinv, hfr⟩

def GzFileMutPost (prog : Prog) (gEnv : Env) (retOk : Val → Prop) (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  retOk ret ∧ os'.strerrorBlk = os.strerrorBlk ∧
  (OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∨
   ∃ (gb : BlockId) (clearMsg : Bool) (freed : BlockId → Prop),
     args.head? = some (.ptr gb 0) ∧ OSLocalEffect m m' os os' [] (fun b => b = gb) (fun _ => False) freed ∧
     ∀ gw : GzWitness, gw.gzBid = gb → GzStateInv prog.tags gEnv m gw →
       let gw' := if clearMsg then { gw with msg? := none } else gw
       GzStateInv prog.tags gEnv m' gw' ∧ (∀ b, freed b ↔ b ∈ gw.ownedList ∧ b ∉ gw'.ownedList) ∧
       (GzStrmMsgSafe prog.tags m os gb → GzStrmMsgSafe prog.tags m' os' gb) ∧
       (GzRest prog.tags m gb → GzRest prog.tags m' gb))

private theorem gzFileMutPost_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {extra : List Val → Prop} {retOk : Val → Prop}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzFilePre prog gEnv m0 os0 extra m_clean os args)
    (hpo : GzFileMutPost prog gEnv retOk m os args rv m' os') :
    ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ os'.strerrorBlk = os.strerrorBlk ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  rcases hpo with ⟨_, hstr, hdisj⟩
  rcases hdisj with heff | ⟨gb, _, freed, hhd, heff, _⟩
  · exact ⟨[], fun _ => False, fun _ => False, fun _ => False, heff, hstr, fun _ _ => ⟨fun ht => False.elim (touchesBlock_nil _ ht), id⟩⟩
  · rcases hp with ⟨_, file, rest, rfl, _, hfile⟩; simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    rcases hfile with hc | ⟨gw, hpeq, hinv, _⟩; cases hc; injection hpeq with hgb; subst hgb
    have hgb_not := hslot.not_mem_of_some (hinv.2.1.choose_spec.1)
    exact ⟨[], fun b => b = gw.gzBid, fun _ => False, freed, heff, hstr, fun x hx => ⟨fun ht => False.elim (touchesBlock_nil _ ht), fun heq => hgb_not (heq ▸ hx)⟩⟩

private theorem gzFileMutPost_post_ext {prog : Prog} {gEnv : Env} {retOk : Val → Prop}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzFileMutPost prog gEnv retOk m0' os0' args rv m1 os') :
    GzFileMutPost prog gEnv retOk m0' os0' args rv m2 os' := by
  rcases hpo with ⟨hr, hstr, hdisj⟩
  exact ⟨hr, hstr, hdisj.imp (fun he => he.post_ext hle hblks) fun ⟨gb, cm, fr, hhd, he, hall⟩ =>
    ⟨gb, cm, fr, hhd, he.post_ext hle hblks, fun gw hbid hinv => let ⟨hi', hfr, hsf⟩ := hall gw hbid hinv; ⟨GzStateInv.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hi', hfr,
      fun hs => (hsf.1 hs).congr_block (hblks gb) rfl, fun hr => (hsf.2 hr).congr_block (hblks gb)⟩⟩⟩

private theorem gzFileMutPost_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {extra : List Val → Prop} {retOk : Val → Prop}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (_ : GzFilePre prog gEnv m0 os0 extra m_clean os args)
    (hpo : GzFileMutPost prog gEnv retOk m os args rv m_after os') :
    GzFileMutPost prog gEnv retOk m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpo with ⟨hr, hstr, hdisj⟩
  exact ⟨hr, hstr, hdisj.imp (fun he => he.post_drop hslot (fun _ _ h => h))
    fun ⟨gb, cm, fr, hhd, he, hall⟩ =>
      ⟨gb, cm, fr, hhd, he.post_drop_no_stack_freed hslot,
       fun gw hbid hinv_c =>
         let ⟨hi', hfr, hsf⟩ := hall gw hbid (hslot.mono_gzStateInv hinv_c)
         have hga : m.blocks gb = m_clean.blocks gb := hbid ▸ hslot.agree gw.gzBid (hslot.not_mem_of_some hinv_c.2.1.choose_spec.1)
         have hgd : (dropBlks m_after bs).blocks gb = m_after.blocks gb := hbid ▸
           dropBlks_blocks_not_mem _ _ (hslot.not_mem_of_some hinv_c.2.1.choose_spec.1)
         ⟨hslot.drop_gzStateInv hstk hi', hfr, fun hs => (hsf.1 (hs.congr_block hga rfl)).congr_block hgd rfl,
           fun hr => (hsf.2 (hr.congr_block hga)).congr_block hgd⟩⟩⟩

noncomputable def gzFileMutSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {extra : List Val → Prop} {retOk : Val → Prop} (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (fn : FnDef)
    (hfn : prog.fns fn.name = some fn) (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret : fn.retTy.isVoid = false ∨ (fn.retTy = .void ∧ ∀ v, retOk v → v = .void))
    (hvc : vcFn prog zlibPointerConfig specs fn (annotateCStmt {} fn.body) (GzFilePre prog gEnv m0 os0 extra) (GzFileMutPost prog gEnv retOk)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn (GzFilePre prog gEnv m0 os0 extra) (GzFileMutPost prog gEnv retOk) :=
  FrozenCallSpec.of_vcFn_osLocalEffect specs fn (annotateCStmt {} fn.body) _ _ hfn (erase_annotateCStmt {} _) hsc
    (hret.imp id fun ⟨hv, hr⟩ => ⟨hv, fun _ _ _ _ _ _ hp => hr _ hp.1⟩) (fun hp => hp.1)
    gzFileMutPost_eff gzFileMutPost_post_ext (fun hslot hp => hp.mono hslot) gzFileMutPost_post_drop hvc

theorem vcExprR_gz_off_max {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {charBitSym : Option String} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i64 (BitVec.ofInt 64 (2 ^ 63 - 1))) (.int .i64) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh
      (.paren (.binary .add (.binary .mul (.paren (.binary .sub (.paren (.binary .shl (.cast (.typedef "z_off64_t" (.int .i64)) (.lit 1)) (.paren (.binary .sub (.binary .mul (.paren (.sizeOfTy (.typedef "z_off64_t" (.int .i64)))) (.lit 8 .i32 .none .dec charBitSym)) (.lit 2))))) (.lit 1))) (.lit 2)) (.lit 1))) K := by
  have hsz8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by rw [sizeofTy_typedef, sizeofTy_int]; rfl
  repeat unfold vcExprR
  apply vcCast_int rfl; gz_int_dsimp
  rw [hsz8]; unfold vcBinary; unfold vcIntBinOp; gz_int_dsimp
  simp only [Bool.false_eq_true, false_implies, true_implies, true_and, ↓reduceIte]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact k_congr_i64 rfl hk

/-! ## 4. `gzrewind` (`vcFn` + `FrozenCallSpec`) -/

def GzRewindPost (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  (∃ r : BitVec 32, ret = .int .i32 r) ∧ os'.strerrorBlk = os.strerrorBlk ∧
  ((ret = .int .i32 (BitVec.ofInt 32 (-1)) ∧ OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False)) ∨
   (ret = .int .i32 0 ∧ ∃ (gb : BlockId) (freed : BlockId → Prop), args = [.ptr gb 0] ∧
     OSLocalEffect m m' os os' [] (fun b => b = gb) (fun _ => False) freed ∧
     ∀ gw : GzWitness, gw.gzBid = gb → GzStateInv prog.tags gEnv m gw →
       GzStateInv prog.tags gEnv m' { gw with msg? := none } ∧ (∀ b, freed b ↔ gw.msg? = some b) ∧
       readIntField? prog.tags m' (.ptr gb 0) "gzFile_s" "pos" = some 0 ∧ readNatField? prog.tags m' (.ptr gb 0) "gzFile_s" "have" = some 0 ∧
       readIntField? prog.tags m' (.ptr gb 0) "gz_state" "skip" = some 0 ∧ readIntField? prog.tags m' (.ptr gb 0) "gz_state" "past" = some 0 ∧
       (GzStrmMsgSafe prog.tags m os gb → GzStrmMsgSafe prog.tags m' os' gb) ∧
       (GzRest prog.tags m gb → GzRest prog.tags m' gb)))

private noncomputable def gzrewindSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (gzlibLibcSpecEnv h userExt) (gz_resetCoreSpec h userExt).spec

private theorem gzrewind_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (gzrewindSpecs h userExt) gzlibTU_fn_gzrewind (annotateCStmt {} gzlibTU_fn_gzrewind.body)
      (GzFilePre prog gEnv m0 os0 (· = [])) (GzRewindPost prog gEnv) := by
  let specs := gzrewindSpecs h userExt
  have hlu_r : specs.toContracts "gz_reset" = some (gz_resetCoreSpec h userExt).spec.toCallContract := by
    have h1 : specs "gz_reset" = some (gz_resetCoreSpec h userExt).spec := (gz_resetCoreSpec h userExt).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hlu_l : specs.toContracts "LSEEK" = (gzlibLibcSpecEnv h userExt).toContracts "LSEEK" := by
    have h1 : specs "LSEEK" = gzlibLibcSpecEnv h userExt "LSEEK" := by dsimp only [specs, gzrewindSpecs]; exact SpecEnv.insert_ne _ _ (by rw [(gz_resetCoreSpec h userExt).sym_eq]; decide)
    simp [SpecEnv.toContracts, h1]
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, file, _, rfl, rfl, hfile⟩
  change vcStmt prog zlibPointerConfig specs (prog.fnStatics "gzrewind" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzrewind, List.nil_append]; dsimp only [gzlibTU_fn_gzrewind, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
  gz_file_entry hfn_ne
  rcases hfile with rfl | ⟨gw, rfl, hgz_inv, hfresh⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_); gz_steps h
    exact ⟨⟨_, rfl⟩, rfl, Or.inl ⟨rfl, OSLocalEffect.refl m os⟩⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    have hinv0 := hgz_inv; rcases hgz_inv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, fd, _, _, _, _, _, _, _, _, err, _, _, f1, f2, _, _, _, _, _, _, _, _, f11, _, _, b1, _, _, _, _, _, _, _, _, _, hmr, _, _, _, _⟩
    have hok_g := gzStateLayoutOK_of_init h
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
        (((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "err" (.int .i32 (BitVec.ofInt 32 err))).set "fd" (.int .i32 (BitVec.ofInt 32 fd))) :=
      (((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
        (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f2).2.2
    have hmi : (BitVec.ofInt 32 mode).toInt = mode := by rcases b1 with rfl | rfl <;> decide
    have hei : (BitVec.ofInt 32 err).toInt = err := by obtain ⟨h1, h2, _⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    -- `if (state->mode != GZ_READ || (state->err != Z_OK && state->err != Z_BUF_ERROR)) return -1;`
    rw [vcStmtListGen_cons_mk]
    refine vcStmt_if_logOr_pure (P := decide (mode ≠ 7247)) (Q := decide (err ≠ 0) && decide (err ≠ -5))
      (by unfold vcExprR; gz_read h, hsat, "mode"; unfold vcExprR; refine vcBinary_i32_ne ?_; rw [hmi]; simp)
      (fun _ => by
        unfold vcExprR; unfold vcExprR; unfold vcExprR; gz_read h, hsat, "err"; unfold vcExprR; refine vcBinary_i32_ne ?_; rw [hei, show (BitVec.ofInt 32 0).toInt = 0 by decide]
        by_cases he0 : err = 0
        · simp only [he0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact vcBranch_int_eq_zero rfl ⟨trivial, trivial⟩
        · simp only [he0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Bool.true_and]; apply vcBranch_int_ne_zero (by decide)
          unfold vcExprR; gz_read h, hsat, "err"; refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_ne ?_)
          rw [hei, show (BitVec.ofInt 32 (-5)).toInt = -5 by decide]
          by_cases hem5 : err = -5
          · simp only [hem5, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; exact vcBranch_int_eq_zero rfl ⟨trivial, trivial⟩
          · simp only [hem5, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) ⟨trivial, trivial⟩)
      (fun _ => by unfold vcStmtGen; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_); dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨⟨_, rfl⟩, rfl, Or.inl ⟨rfl, OSLocalEffect.refl m os⟩⟩)
      (fun hmode_f _ => ?_)
    have hmr_eq : mode = 7247 := by simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hmode_f; exact hmode_f
    obtain ⟨_, _, start, _, _, _, hstart_f, _, _⟩ := hmr hmr_eq
    have hsat_s := hsat.withField (by gz_schema_field_tac : gzStateSchema.field? "start" = some _) (readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hstart_f).2.2
    -- `if (LSEEK(state->fd, state->start, SEEK_SET) == -1) return -1;`
    rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_LSEEK ?_; try dsimp only [CTy.unqual]; rw [hlu_l]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; gz_read h, hsat_s, "fd"; unfold vcCallArgs; gz_read h, hsat_s, "start"
    rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
    refine ⟨⟨hlib.validErrno, BitVec.ofInt 32 fd, BitVec.ofInt 64 start, 0, by gz_ext_args⟩, ?_⟩
    rintro _ m1 os1 ⟨heo1, lret, _, rfl⟩
    have hos1 := heo1.1; subst os1; have heff1 := OSLocalEffect.of_errnoOnly_valid hlib.validErrno heo1
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcBinary_i64_i32_cmp (Or.inl rfl) rfl rfl ?_)
    have hlr : (BitVec.ofInt 64 lret.toInt).toInt = lret.toInt := by change (BitVec.ofInt 64 lret.toBitVec.toInt).toInt = lret.toBitVec.toInt; simp
    rw [hlr, show (BitVec.ofInt 32 (-1)).toInt = -1 by decide]; simp only [Sem.cmpOrd]
    by_cases hlm1 : lret.toInt = -1
    · simp only [hlm1, beq_self_eq_true]; apply vcBranch_int_ne_zero (by decide)
      unfold vcStmtGen; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_); dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact ⟨⟨_, rfl⟩, rfl, Or.inl ⟨rfl, heff1⟩⟩
    · simp only [beq_false_of_ne hlm1, Bool.false_eq_true]; apply vcBranch_int_eq_zero rfl
      -- `gz_reset(state); return 0;`
      have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := OSLocalEffect.to_libGlobalsOk hlib heff1 (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => rfl⟩) (fun _ => rfl)
      have hgz_inv1 : GzStateInv prog.tags gEnv m1 gw := GzStateInv.congr_blocks (fun b hb => heo1.2.2.1 b (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh b hb).2))
        (fun b _ hbm _ hbp => heo1.2.2.1 b (fun heq => by subst heq; obtain ⟨_, heb, _, _, hep, _⟩ := hlib.2.2.errnoValid; rw [heb] at hbm; cases hbm; rw [hep] at hbp; cases hbp)) hinv0
      rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
      refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_reset ?_; try dsimp only [CTy.unqual]; rw [hlu_r]
      refine ⟨(gz_resetCoreSpec h userExt).sym_eq, (gz_resetCoreSpec h userExt).retTy_eq.symm, by rw [(gz_resetCoreSpec h userExt).paramTys_eq], (gz_resetCoreSpec h userExt).variadic_eq.symm, ?_⟩
      rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
      refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩; rw [vcCallArgs_nil_mk]; dsimp only [HAppend.hAppend, Append.append, List.append, List.reverse, List.reverseAux, CTy.decay]
      rw [coerceCallArgs_gz_reset h userExt gw.gzBid, (gz_resetCoreSpec h userExt).pre_eq, (gz_resetCoreSpec h userExt).post_eq]
      refine ⟨gzStateInv_to_gzResetPre hlib1 hgz_inv1 hfresh, fun _ m2 os2 ⟨⟨⟨_, _, _, hstr2, _⟩, _⟩, hall2⟩ => ?_⟩
      have hmsg1 : GzMsgMatch prog.tags m1 gw := by
        unfold GzMsgMatch; cases hmg : gw.msg? with
        | none => have hm := hgz_inv1.2.2.2.1; rw [hmg] at hm; exact Or.inl hm
        | some mb => have hm := hgz_inv1.2.2.2.1; rw [hmg] at hm; obtain ⟨_, _, _, hmf⟩ := hm
                     rcases hgz_inv1.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, err1, _, _, _, _, _, _, _, _, _, _, _, _, herr1, _, _, _, hne4, _⟩
                     exact ⟨by rw [herr1]; intro hc; cases hc; exact hne4.1 (by simp [hmg]) rfl, hmf⟩
      obtain ⟨hgz_inv2, heffR, hpos2, hhave2, hskip2, hpast2, hsafe2⟩ := hall2 gw rfl hgz_inv1.2.2.1.choose_spec.2.2 hmsg1
        (fun h0 => by rcases hgz_inv1.2.2.2.2 with ⟨_, _, sz1, _, _, _, _, _, _, _, _, _, _, _, _, hsz1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsz0_1, _, _⟩; rw [h0] at hsz1; cases hsz1; exact ⟨(hsz0_1 rfl).1, (hsz0_1 rfl).2.1, (hsz0_1 rfl).2.2.1⟩)
        (fun _ _ _ => hgz_inv1)
      have heff2 : OSLocalEffect m m2 os os2 [] (fun b => b = gw.gzBid) (fun _ => False) (fun b => gw.msg? = some b) :=
        ((heff1.trans heffR).congr_freed fun b => ⟨fun h => h.elim False.elim And.left, fun h => Or.inr ⟨h, by obtain ⟨_, hb, _⟩ := hinv0.owned_heap b (by simp [GzWitness.ownedList, h]); simp [hb]⟩⟩).mono
          (fun _ _ ⟨_, hc, _⟩ => by cases hc) (fun _ ⟨_, hc, _⟩ => by cases hc)
          (fun _ hb => hb.elim False.elim fun h => h.elim id fun ⟨_, hc⟩ => False.elim hc) (fun _ ha => ha.elim And.left id)
      rw [vcStmtListGen_singleton_mk]; gz_steps h
      refine ⟨⟨0, rfl⟩, hstr2, Or.inr ⟨rfl, gw.gzBid, fun b => gw.msg? = some b, rfl, heff2, fun gw2 hbid2 hinv2 => ?_⟩⟩
      cases gzWitness_eq_of_inv hbid2.symm hinv0 hinv2
      exact ⟨hgz_inv2, fun _ => Iff.rfl, hpos2, hhave2, hskip2, hpast2, fun hs => hsafe2.1 (hs.congr_block
        (heo1.2.2.1 gw.gzBid (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2)) rfl),
        fun hr => hsafe2.2 (hr.congr_block
        (heo1.2.2.1 gw.gzBid (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2)))⟩

private theorem gzrewind_params_scalar : ∀ q ∈ gzlibTU_fn_gzrewind.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzlibTU_fn_gzrewind, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl

private theorem gzrewindPost_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzFilePre prog gEnv m0 os0 (· = []) m_clean os args)
    (hpo : GzRewindPost prog gEnv m os args rv m' os') :
    ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ os'.strerrorBlk = os.strerrorBlk ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  rcases hpo with ⟨_, hstr, hdisj⟩
  rcases hdisj with ⟨_, he⟩ | ⟨_, gb, fr, hargs, he, _⟩
  · exact ⟨[], fun _ => False, fun _ => False, fun _ => False, he, hstr, fun _ _ => ⟨fun ht => False.elim (touchesBlock_nil _ ht), id⟩⟩
  · rcases hp with ⟨_, file, rest, rfl, rfl, hfile⟩; injection hargs with hf _; subst hf
    rcases hfile with hc | ⟨gw, hpe, hi, _⟩; cases hc; injection hpe with hgb; subst hgb
    exact ⟨[], fun b => b = gw.gzBid, fun _ => False, fr, he, hstr, fun x hx => ⟨fun ht => False.elim (touchesBlock_nil _ ht), fun heq => hslot.not_mem_of_some hi.2.1.choose_spec.1 (heq ▸ hx)⟩⟩

private theorem gzrewindPost_post_ext {prog : Prog} {gEnv : Env}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzRewindPost prog gEnv m0' os0' args rv m1 os') :
    GzRewindPost prog gEnv m0' os0' args rv m2 os' := by
  rcases hpo with ⟨hr, hstr, hdisj⟩
  exact ⟨hr, hstr, hdisj.imp (fun ⟨hn, he⟩ => ⟨hn, he.post_ext hle hblks⟩) fun ⟨h0, gb, fr, hargs, he, hall⟩ =>
    ⟨h0, gb, fr, hargs, he.post_ext hle hblks, fun gw hb hi => let ⟨hi', hfr, h1, h2, h3, h4, h5⟩ := hall gw hb hi
      ⟨GzStateInv.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hi', hfr,
       (readIntField?_congr_block prog.tags (hblks gb)).trans h1, (readNatField?_congr_block prog.tags (hblks gb)).trans h2,
       (readIntField?_congr_block prog.tags (hblks gb)).trans h3, (readIntField?_congr_block prog.tags (hblks gb)).trans h4,
       fun hs => (h5.1 hs).congr_block (hblks gb) rfl, fun hr => (h5.2 hr).congr_block (hblks gb)⟩⟩⟩

private theorem gzrewindPost_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (_ : GzFilePre prog gEnv m0 os0 (· = []) m_clean os args)
    (hpo : GzRewindPost prog gEnv m os args rv m_after os') :
    GzRewindPost prog gEnv m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpo with ⟨hr, hstr, hdisj⟩
  refine ⟨hr, hstr, hdisj.imp (fun ⟨hn, he⟩ => ⟨hn, he.post_drop hslot (fun _ _ h => h)⟩)
    fun ⟨h0, gb, fr, hargs, he, hall⟩ => ⟨h0, gb, fr, hargs, he.post_drop_no_stack_freed hslot,
      fun gw hb hi_c => ?_⟩⟩
  subst hb
  obtain ⟨hi', hfr, h1, h2, h3, h4, h5⟩ := hall gw rfl (hslot.mono_gzStateInv hi_c)
  have hga := hslot.agree gw.gzBid (hslot.not_mem_of_some hi_c.2.1.choose_spec.1)
  have hgd : (dropBlks m_after bs).blocks gw.gzBid = m_after.blocks gw.gzBid :=
    dropBlks_blocks_not_mem _ _ (hslot.drop_blocks_eq_of_nonStack hstk hi'.2.1.choose_spec.1 (by rw [hi'.2.1.choose_spec.2.1]; decide)).1
  exact ⟨hslot.drop_gzStateInv hstk hi', hfr, (readIntField?_congr_block prog.tags hgd).trans h1, (readNatField?_congr_block prog.tags hgd).trans h2,
    (readIntField?_congr_block prog.tags hgd).trans h3, (readIntField?_congr_block prog.tags hgd).trans h4,
    fun hs => (h5.1 (hs.congr_block hga rfl)).congr_block hgd rfl, fun hr => (h5.2 (hr.congr_block hga)).congr_block hgd⟩

noncomputable def gzrewindSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gzrewind (GzFilePre prog gEnv m0 os0 (· = [])) (GzRewindPost prog gEnv) :=
  FrozenCallSpec.of_vcFn_osLocalEffect (gzrewindSpecs h userExt) gzlibTU_fn_gzrewind (annotateCStmt {} gzlibTU_fn_gzrewind.body) _ _
    h.prog_fns_gzrewind (erase_annotateCStmt {} _) gzrewind_params_scalar (Or.inl rfl) (fun hp => hp.1)
    gzrewindPost_eff gzrewindPost_post_ext (fun hslot hp => hp.mono hslot) gzrewindPost_post_drop (gzrewind_vcFn h userExt)

end Zlib.Proof
