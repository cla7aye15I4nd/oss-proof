import Zlib.Infback
import Zlib.Proof.SymHeapBridge

/-! # `Zlib.Proof.InfbackInit` — `inflateBackInit_`, `inflateBackEnd`, and `Infback` State Helpers -/

namespace Zlib.Proof.InfbackInit

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof

set_option maxRecDepth 200000

private abbrev BV32 := BitVec IntKind.i32.bits
private abbrev BVU32 := BitVec IntKind.u32.bits

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

abbrev _root_.C99.Proof.VCGen.SymHeap1.mem {tags : TypeEnv} {mInit : Mem} {osInit : OSState}
    {m : Mem} {os : OSState} {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    (_ : SymHeap1 tags mInit osInit m os b off schema vals written freed) : Mem := m

abbrev _root_.C99.Proof.VCGen.SymHeap2.mem {tags : TypeEnv} {mInit : Mem} {osInit : OSState}
    {m : Mem} {os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (_ : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed) : Mem := m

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

local macro "symheap_arrow_rhs1 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  first
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap2.vc_assign_eq1_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro _ $sh))

local macro "symheap_arrow_rhs2 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq2_by_mem $sh (cv := $val)
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp) ?_
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, Sem.ofIntCast,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
    try first
      | rfl
      | decide
      | (simp only [IntKind.bits] at *; refine congrArg (Val.int .u32) (congrArg (BitVec.ofInt 32) ?_); omega)
      | rw [← BitVec.toInt_ofInt, BitVec.ofInt_toInt]
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro _ $sh))

/-! ## 1. `InflateBackInv`, `SafeUserCallbacks`, & `ZlibInv` Helpers -/

theorem isAligned_8_of_readVal_ptr_88 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {el : CTy} {v : Val}
    (hb : m.blocks b = some blk)
    (hr : Sem.readVal tags m b 88 (.ptr el) = some v) :
    Mem.isAligned blk 0 8 = true := by
  unfold Sem.readVal at hr
  simp only [CTy.unqual, hb, bind, Option.bind] at hr
  cases hal : Mem.isAligned blk 88 8 with
  | false => simp [hal, guard] at hr
  | true =>
    unfold Mem.isAligned at hal ⊢
    have h88 : (88 : Int64).toInt = 88 := by decide
    have h0 : (0 : Int64).toInt = 0 := by decide
    simp only [h88, h0, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    omega

/-- Extract a writable `StructAt` on `inflateStateSchema` from `InflateBackInv` via `state->window` at offset 88. -/
theorem inflateBackInv_to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {ibw : InflateBackWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : InflateBackInv prog.tags m strmPtr ibw) :
    StructAt prog.tags m ibw.stBid 0 inflateStateSchema true FieldVals.empty := by
  have hok := inflateStateLayoutOK_of_init h
  have hrf_win : readField? prog.tags m (.ptr ibw.stBid 0) "inflate_state" "window" =
      some (.ptr ibw.winBid ibw.winOff) :=
    hinv.2.2.2.2.2.2.2.2.2.2.1
  have hrd_win := readVal_of_readField?_schema hok rfl (by zlib_schema_field_tac) hrf_win
  have h88 : Int64.ofInt ((0 : Int64).toInt + (88 : Nat)) = 88 := by decide
  rw [h88] at hrd_win
  exact HeapRwBlock.to_structAt_of_aligned hok hinv.1
    (fun blk hb => isAligned_8_of_readVal_ptr_88 hb hrd_win)

theorem _root_.Zlib.Proof.InflateBackInv.unique {tags : TypeEnv} {m : Mem} {strmPtr : Val}
    {ibw1 ibw2 : InflateBackWitness}
    (h1 : InflateBackInv tags m strmPtr ibw1)
    (h2 : InflateBackInv tags m strmPtr ibw2) : ibw1 = ibw2 := by
  rcases ibw1 with ⟨st1, wb1, wo1, wbits1⟩
  rcases ibw2 with ⟨st2, wb2, wo2, wbits2⟩
  have hst := h1.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.1
  injection hst with hp; injection hp with hbid _
  subst hbid
  have hwin := h1.2.2.2.2.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.2.2.2.2.1
  injection hwin with hp; injection hp with hwbid hwoff
  have hwb := h1.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.2.2.2.2.2.1
  injection hwb with hwbits
  dsimp only at hwbid hwoff hwbits
  subst hwbid hwoff hwbits; rfl

/-- Derive `SafeUserCallbacks` at `(v, owned)` from the `Goal.libz_safety` disjoint-set callback
hypothesis whenever `owned` is enumerated by a finite list `ownedList`. -/
theorem safeUserCallbacks_of_ownedList {tags : TypeEnv} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler}
    (ownedList : List BlockId) (hown_iff : ∀ b, owned b ↔ b ∈ ownedList)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks tags m0 v0 owned0 userWrite userExt) :
    SafeUserCallbacks tags m0 v owned userWrite userExt := by
  let v0 : ClientView :=
    { streams := v.streams ++ ownedList.map (fun b => (b, .deflate)), gzFiles := v.gzFiles }
  have hs0 := hcb v0 (fun _ => False) (fun _ ⟨hf, _⟩ => hf)
  have hv0_ib : ∀ sb, (sb, .inflateBack) ∈ v.streams → (sb, .inflateBack) ∈ v0.streams :=
    fun sb hsb => List.mem_append_left _ hsb
  have hallow_imp : ∀ os m args b,
      (¬ LibProtected m0 (fun _ => False) os m b ∧ (∀ k, (b, k) ∉ v0.streams) ∧
        (∀ sb, (sb, .inflateBack) ∈ v0.streams →
          PtrBlock ((readField? tags m ((readField? tags m (.ptr sb 0) "z_stream_s" "state").getD .null)
            "inflate_state" "window").getD .null) ≠ some b) ∧
        (userWrite b ∨ (m.blocks b).isNone ∨ (∃ op noff, args = [op, Val.ptr b noff]))) →
      (¬ LibProtected m0 owned os m b ∧ (∀ k, (b, k) ∉ v.streams) ∧
        (∀ sb, (sb, .inflateBack) ∈ v.streams →
          PtrBlock ((readField? tags m ((readField? tags m (.ptr sb 0) "z_stream_s" "state").getD .null)
            "inflate_state" "window").getD .null) ≠ some b) ∧
        (userWrite b ∨ (m.blocks b).isNone ∨ (∃ op noff, args = [op, Val.ptr b noff]))) := by
    rintro os m args b ⟨hnprot0, hnv0, hwin0, hwr0⟩
    refine ⟨?_, fun k hkv => hnv0 k (List.mem_append_left _ hkv),
      fun sb hsb => hwin0 sb (hv0_ib sb hsb), hwr0⟩
    rintro (ho | he | hs | hm0 | hgl)
    · exact hnv0 .deflate (List.mem_append_right _ (List.mem_map.mpr ⟨b, (hown_iff b).mp ho, rfl⟩))
    · exact hnprot0 (Or.inr (Or.inl he))
    · exact hnprot0 (Or.inr (Or.inr (Or.inl hs)))
    · exact hnprot0 (Or.inr (Or.inr (Or.inr (Or.inl hm0))))
    · exact hnprot0 (Or.inr (Or.inr (Or.inr (Or.inr hgl))))
  refine ⟨hs0.1, fun sym args m os out hext => ?_⟩
  obtain ⟨hnoub, hok⟩ := hs0.2 sym args m os out hext
  refine ⟨hnoub, fun ret m' os' hout => ?_⟩
  obtain ⟨herr, hstr, hfp0, hnhl0, hin0, hout0, hnext, hstk0⟩ := hok ret m' os' hout
  refine ⟨herr, hstr,
    ⟨fun b hs hna => hfp0.1 b hs (fun ha0 => hna (hallow_imp os m args b ha0)),
     fun b blk hn hs hna => hfp0.2 b blk hn hs (fun ha0 => hna (hallow_imp os m args b ha0))⟩,
    fun b blk hs hk => (hnhl0 b blk hs hk).imp id False.elim,
    fun op nb noff hargs => ?_, hout0, hnext, hstk0⟩
  obtain ⟨avail, hret, hbuf, hbud⟩ := hin0 op nb noff hargs
  refine ⟨avail, hret, hbuf.imp id ?_, hbud⟩
  rintro ⟨bs, pb, po, hrd, hdec, hrd_pb, hnprot0, hnv0, hwin0, hnstk⟩
  refine ⟨bs, pb, po, hrd, hdec, hrd_pb, ?_,
    fun k hkv => hnv0 k (List.mem_append_left _ hkv),
    fun sb hsb => hwin0 sb (hv0_ib sb hsb), hnstk⟩
  rintro (ho | he | hs | hm0 | hgl)
  · exact hnv0 .deflate (List.mem_append_right _ (List.mem_map.mpr ⟨pb, (hown_iff pb).mp ho, rfl⟩))
  · exact hnprot0 (Or.inr (Or.inl he))
  · exact hnprot0 (Or.inr (Or.inr (Or.inl hs)))
  · exact hnprot0 (Or.inr (Or.inr (Or.inr (Or.inl hm0))))
  · exact hnprot0 (Or.inr (Or.inr (Or.inr (Or.inr hgl))))

/-- Under `hcb : ∀ v0 owned0, DisjointSets owned0 userWrite → SafeUserCallbacks ...`, every
`out_func` callback preserves every pre-existing block (including any active input buffer `ib`). -/
theorem safeUserCallbacks_out_preserves_some {tags : TypeEnv} {m0 : Mem}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks tags m0 v0 owned0 userWrite userExt)
    {sym : String} {op buf len : Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (hext : userExt sym [op, buf, len] m os (.ok ret m' os'))
    {b : BlockId} (hsome : (m.blocks b).isSome = true) :
    m'.blocks b = m.blocks b := by
  let v0 : ClientView := { streams := [(b, .deflate)], gzFiles := [] }
  have hs0 := hcb v0 (fun _ => False) (fun _ ⟨hf, _⟩ => hf)
  have hfp := ((hs0.2 sym [op, buf, len] m os (.ok ret m' os') hext).2 ret m' os' rfl).2.2.1
  exact hfp.1 b hsome (fun ha => ha.2.1 .deflate (List.mem_singleton.mpr rfl))

private theorem nodup_append_disj_ib {α : Type _} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : l₁.Nodup ∧ l₂.Nodup ∧ ∀ x, x ∈ l₁ → x ∉ l₂ := by
  induction l₁ with
  | nil => simp_all
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    rcases h with ⟨⟨hna1, hna2⟩, htail⟩
    obtain ⟨ht1, ht2, hdisj⟩ := ih htail
    refine ⟨List.nodup_cons.mpr ⟨hna1, ht1⟩, ht2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hna2
    · exact hdisj x hxt

private theorem nodup_append_of_disj_ib {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩

private theorem stream_ne_errno_ib {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} {p : BlockId × StreamWit}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hp_inv : StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2) : p.1 ≠ os.errnoBlk := by
  rcases p with ⟨pb, pw⟩
  dsimp only at hp_inv ⊢
  intro heq; subst heq
  have hst_f := hp_inv.state_eq
  obtain ⟨eblk, heb, hesz, _, _, _⟩ := hInv.toBaseInv.errnoValid
  unfold readField? at hst_f
  rw [hInv.2.1.prog_tags_eq, fieldLayout_z_stream_s_state, ← hInv.2.1.prog_tags_eq] at hst_f
  unfold Sem.readVal Mem.readBytes at hst_f
  have hbad : Mem.inBounds eblk 56 8 = false := by simp [Mem.inBounds, hesz]
  cases ha : Mem.isAligned eblk 56 8 <;>
    simp [ha, CTy.unqual, heb, hbad, guard, failure, Alternative.failure, bind, Option.bind] at hst_f

private theorem stream_some_of_inv_ib {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {p : BlockId × StreamWit}
    (hp_inv : StreamStateInv tags gEnv m p.1 p.2.kind p.2)
    (hp_ne_st : p.1 ≠ p.2.stBid) : (m.blocks p.1).isSome = true := by
  have hst_f := hp_inv.state_eq
  cases hpb : m.blocks p.1 with
  | some _ => rfl
  | none =>
    exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
    cases hfl : fieldLayout? tags (.structTy "z_stream_s") "state" with
    | none => simp [hfl] at hst_f
    | some fl =>
      simp only [hfl, bind, Option.bind] at hst_f
      cases hu : fl.2.unqual <;> simp [hu, hpb, CTy.intKind?, CTy.unqual] at hst_f
      exact hp_ne_st hst_f.1

/-- Add a brand-new `inflateBack` stream `(sb, .inflateBack ibw)` to `ZlibInv`. -/
theorem ZlibInv.add_inflateBack_stream
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {ibw : InflateBackWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hno_stream : ∀ k, ¬ v.hasStream (.ptr sb 0) k)
    (hsb_tc : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hwin_not_own : ¬ owned ibw.winBid)
    (hibw_inv : InflateBackInv prog.tags m' (.ptr sb 0) ibw)
    (hst_fresh : (m.blocks ibw.stBid).isNone = true ∧ (m0.blocks ibw.stBid).isNone = true ∧
      ibw.stBid ≠ os0.errnoBlk ∧ ibw.stBid ≠ sb)
    (heff : LocalEffect m m' os os [(sb, 0, 112)] (fun _ => False) (fun b => b = ibw.stBid) (fun _ => False)) :
    ∃ owned',
      (∀ b, owned' b ↔ owned b ∨ b = ibw.stBid) ∧
      OwnedFresh m owned owned' ∧
      ZlibInv prog gEnv m0 os0 (v.addStream (.ptr sb 0) .inflateBack) owned' m' os := by
  rcases hInv with ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hInv : ZlibInv prog gEnv m0 os0 v owned m os :=
    ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  let streamWits' := (sb, .inflateBack ibw) :: streamWits
  let v' := v.addStream (.ptr sb 0) .inflateBack
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams := by
    simp only [streamWits', v', ClientView.addStream, PtrBlock, List.map_cons, hms]; rfl
  have hsb_not_in_v : sb ∉ v.streams.map Prod.fst := by
    intro hm; rcases List.mem_map.mp hm with ⟨⟨b, k⟩, hmem, rfl⟩
    exact hno_stream k ⟨b, rfl, hmem⟩
  have hnd_v' : (v'.streams.map Prod.fst).Nodup := by
    simp only [v', ClientView.addStream, PtrBlock, List.map_cons, List.nodup_cons]
    exact ⟨hsb_not_in_v, hnd_v⟩
  have hst_not_old : ibw.stBid ∉ allOwnedList streamWits gzWits := by
    intro hmem
    have hnone := hst_fresh.1
    have hex : ∃ blk, m.blocks ibw.stBid = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
      simp only [allOwnedList, List.mem_append, List.mem_flatMap] at hmem
      rcases hmem with ⟨p, hp, hbp⟩ | ⟨gw, hgw, hbg⟩
      · exact (hst p hp).1.owned_heap ibw.stBid hbp
      · exact (hgz gw hgw).owned_heap ibw.stBid hbg
    obtain ⟨blk, hbm, _, _⟩ := hex
    rw [Option.isNone_iff_eq_none] at hnone; rw [hbm] at hnone; cases hnone
  have hnd_all' : (allOwnedList streamWits' gzWits).Nodup := by
    change (ibw.stBid :: allOwnedList streamWits gzWits).Nodup
    exact List.nodup_cons.mpr ⟨hst_not_old, hnd_all⟩
  have hown'_iff : ∀ b, owned' b ↔ owned b ∨ b = ibw.stBid := by
    intro b; rw [hown b]
    change b ∈ ibw.stBid :: allOwnedList streamWits gzWits ↔ b ∈ allOwnedList streamWits gzWits ∨ b = ibw.stBid
    rw [List.mem_cons]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  have hownf : OwnedFresh m owned owned' := fun b hb =>
    ((hown'_iff b).mp hb).imp id fun heq => by rw [heq]; exact hst_fresh.1
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, _, _⟩; cases hpeq0
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, 0, 112)] b ∧ ¬ False ∧ ¬ False := by
    intro b hm0b hne
    have hne_sb : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne
    exact ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm, id, id⟩
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm _ hro
    have hne_sb : b ≠ sb := fun heq => by subst heq; rw [hsblk0] at hbm; cases hbm; rw [hsperm0] at hro; cases hro
    exact heff.2.2.1 b (by simp [hbm])
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm) id id
  have hne_st_of_some : ∀ b, (m.blocks b).isSome = true → b ≠ ibw.stBid := by
    intro b hsome heq; subst heq
    have hnone := hst_fresh.1; rw [Option.isNone_iff_eq_none] at hnone; rw [hnone] at hsome; cases hsome
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned') (LocalEffect.to_osLocalEffect heff) hsw_old hgz hroG
    (fun _ => True) (fun _ => True)
    (fun p hp _ => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_ne_sb : p.1 ≠ sb := fun heq =>
        hsb_not_in_v (heq ▸ hms ▸ List.mem_map.mpr ⟨(p.1, p.2.kind), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)
      have hp_some : (m.blocks p.1).isSome = true :=
        stream_some_of_inv_ib hp_inv (fun heq => hp_not_own (heq ▸ (hown p.2.stBid).mpr (mem_allOwnedList_of_stream hp p.2.stBid_mem_ownedList)))
      have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_ib hInv hp_inv
      refine ⟨⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hp_ne_sb hrb.symm, id, id, hp_ne_err, fun _ => rfl⟩,
        fun y hy => ⟨by
            rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
            exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_stream hp hy)),
          id, id,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hBase.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw' heq => ⟨id, fun _ => rfl, fun ho' => by
          rcases (hown'_iff ibw'.winBid).mp ho' with ho | hmem
          · exact hp_not_win ibw' heq ho
          · rcases p with ⟨pb, dw | iw_p | ibw_p⟩
            · cases heq
            · cases heq
            · dsimp only at heq hp_inv; injection heq with heq_ibw; subst ibw_p
              dsimp only [StreamStateInv, StreamWit.kind] at hp_inv
              rcases hp_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hpeq_w, hwb, _⟩; cases hpeq_w
              exact hne_st_of_some ibw'.winBid (by simp [hwb]) hmem⟩,
        fun ho' => ((hown'_iff p.1).mp ho').elim hp_not_own (hne_st_of_some p.1 hp_some)⟩)
    (fun gw hgw _ y hy => ⟨by
        rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
        exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_gz hgw hy)),
      id, id,
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hBase.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1 ∧
      (∀ ibw', p'.2 = .inflateBack ibw' → ¬ owned' ibw'.winBid) := by
    intro p' hp'
    rcases List.mem_cons.mp hp' with rfl | hpt
    · refine ⟨hibw_inv, fun ho' => ((hown'_iff sb).mp ho').elim hsb_not_own
        (fun hm => hst_fresh.2.2.2 hm.symm), fun ibw' heq ho' => ?_⟩
      injection heq with heq_ibw; subst ibw'
      exact ((hown'_iff ibw.winBid).mp ho').elim hwin_not_own hibw_inv.2.2.1
    · exact hunt_sw p' hpt trivial
  exact ⟨owned', hown'_iff, hownf,
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v' hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))⟩

private theorem mem_flatMap_filter_ib {α β : Type _} [DecidableEq α]
    {f : α → List β} {l : List α} {p : α → Bool} {x : β}
    (h : x ∈ (l.filter p).flatMap f) : x ∈ l.flatMap f := by
  rw [List.mem_flatMap] at h ⊢
  rcases h with ⟨a, ha, hx⟩
  exact ⟨a, (List.mem_filter.mp ha).1, hx⟩

private theorem nodup_flatMap_filter_ib {α β : Type _}
    {f : α → List β} {l : List α} (p : α → Bool)
    (h : (l.flatMap f).Nodup) : ((l.filter p).flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨ha, ht, hdisj⟩ := nodup_append_disj_ib h
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih ht
    · simp only [↓reduceIte, List.flatMap_cons]
      refine nodup_append_of_disj_ib ha (ih ht) (fun x hxa hxt => ?_)
      rw [List.mem_flatMap] at hxt; rcases hxt with ⟨b, hb, hxb⟩
      exact hdisj x hxa (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp hb).1, hxb⟩)

private theorem stream_owned_disj_ib {streamWits : List (BlockId × StreamWit)} {sb : BlockId} {ibw : InflateBackWitness}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hsw0_mem : (sb, .inflateBack ibw) ∈ streamWits) :
    ∀ p ∈ streamWits, p.1 ≠ sb → ∀ y ∈ p.2.ownedList, y ≠ ibw.stBid := by
  intro p hp hne
  have hp_ne : p ≠ (sb, .inflateBack ibw) := fun heq => hne (congrArg Prod.fst heq)
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_ib hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hsw0_mem with h0hd | h0tl
    · exact False.elim (hp_ne h0hd.symm)
    · intro y hy hy_eq; subst hy_eq
      exact hd_disj ibw.stBid hy (List.mem_flatMap.mpr ⟨(sb, .inflateBack ibw), h0tl, by simp [StreamWit.ownedList, InflateBackWitness.ownedList]⟩)
    · subst h0hd; intro y hy hy_eq; subst hy_eq
      exact hd_disj ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList]) (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

private theorem filter_map_kind_ib (sb : BlockId) (l : List (BlockId × StreamWit)) :
    (l.filter (fun p => p.1 != sb)).map (fun p => (p.1, p.2.kind)) =
      (l.map (fun p => (p.1, p.2.kind))).filter (fun x => x.1 != sb) := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.filter_cons, List.map_cons]
    cases (p.1 != sb)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [↓reduceIte, List.map_cons, ih]

/-- Remove a closed `inflateBack` stream `(sb, .inflateBack ibw)` from `ZlibInv`. -/
theorem ZlibInv.remove_inflateBack_stream
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {ibw : InflateBackWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : (sb, .inflateBack) ∈ v.streams)
    (hsb_tc : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hibw_inv : InflateBackInv prog.tags m (.ptr sb 0) ibw)
    (heff : LocalEffect m m' os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun b => b = ibw.stBid)) :
    ∃ owned',
      (∀ b, owned' b → owned b) ∧
      OwnedFresh m owned owned' ∧
      ZlibInv prog gEnv m0 os0 (v.removeStream (.ptr sb 0)) owned' m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, _, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  obtain ⟨hnd_sflat, hnd_gflat, hdisj_sg⟩ := nodup_append_disj_ib hnd_all
  have hsw0_eq : sw0 = .inflateBack ibw := by
    cases sw0 with
    | deflate _ | inflate _ => cases hsw0_kind
    | inflateBack ibw0 =>
      dsimp only [StreamStateInv] at hsw0_inv
      exact congrArg StreamWit.inflateBack (hsw0_inv.unique hibw_inv)
  subst hsw0_eq
  let streamWits' := streamWits.filter (fun p => p.1 != sb)
  let v' := v.removeStream (.ptr sb 0)
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams := by
    simp only [streamWits', v', ClientView.removeStream, PtrBlock, ← hms]
    exact filter_map_kind_ib sb streamWits
  have hnd_v' : (v'.streams.map Prod.fst).Nodup := by
    simp only [v', ClientView.removeStream, PtrBlock]
    have hfilt : ∀ l : List (BlockId × StreamKind),
        (l.filter (fun x => x.1 != sb)).map Prod.fst = (l.map Prod.fst).filter (fun x => x != sb) := by
      intro l; induction l with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.filter_cons, List.map_cons]
        cases (p.1 != sb)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.map_cons, ih]
    rw [hfilt]; exact hnd_v.filter _
  have hnd_sflat' : (streamWits'.flatMap (fun p => p.2.ownedList)).Nodup :=
    nodup_flatMap_filter_ib (fun p => p.1 != sb) hnd_sflat
  have hnd_all' : (allOwnedList streamWits' gzWits).Nodup :=
    nodup_append_of_disj_ib hnd_sflat' hnd_gflat
      (fun x hx1 hx2 => hdisj_sg x (mem_flatMap_filter_ib hx1) hx2)
  have hown'_sub : ∀ b, owned' b → owned b := by
    intro b hb; apply (hown b).mpr
    simp only [owned', allOwnedList, List.mem_append] at hb ⊢
    exact hb.imp mem_flatMap_filter_ib id
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, _, _⟩; cases hpeq0
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, 0, 112)] b ∧ ¬ False ∧ b ≠ ibw.stBid := by
    intro b hm0b hne
    have hne_sb : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne
    refine ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm, id, fun heq => ?_⟩
    subst heq
    have hf := (hsw0_fresh ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])).1
    cases h0 : m0.blocks ibw.stBid <;> simp [h0] at hm0b hf
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have hne_sb : b ≠ sb := fun heq => by subst heq; rw [hsblk0] at hbm; cases hbm; rw [hsperm0] at hro; cases hro
    have hne_st : b ≠ ibw.stBid := fun heq => by
      subst heq
      obtain ⟨_, hhb, hhk, _⟩ := hibw_inv.1
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    exact heff.2.2.1 b (by simp [hbm])
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm) id hne_st
  have hdisj_other := stream_owned_disj_ib hnd_sflat hsw0_mem
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned') (LocalEffect.to_osLocalEffect heff) hsw_old hgz hroG
    (fun p => p.1 ≠ sb) (fun _ => True)
    (fun p hp hne_p => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_ib hInv hp_inv
      refine ⟨⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_p hrb.symm, id,
          fun heq => hp_not_own (heq ▸ hsw0_own _ (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])),
          hp_ne_err, fun _ => rfl⟩,
        fun y hy => ⟨by
            rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
            exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_stream hp hy)),
          id, hdisj_other p hp hne_p y hy,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hInv.toBaseInv.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw' heq => ⟨fun hst_eq => hp_not_win ibw' heq
            (hst_eq ▸ hsw0_own _ (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])),
          fun _ => rfl, fun ho' => hp_not_win ibw' heq (hown'_sub _ ho')⟩,
        fun ho' => hp_not_own (hown'_sub _ ho')⟩)
    (fun gw hgw _ y hy => ⟨by
        rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
        exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_gz hgw hy)),
      id, fun heq => by
        subst heq
        exact hdisj_sg ibw.stBid
          (List.mem_flatMap.mpr ⟨(sb, .inflateBack ibw), hsw0_mem, by simp [StreamWit.ownedList, InflateBackWitness.ownedList]⟩)
          (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩),
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hInv.toBaseInv.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1 ∧
      (∀ ibw', p'.2 = .inflateBack ibw' → ¬ owned' ibw'.winBid) := by
    intro p' hp'
    obtain ⟨hmem, hne_b⟩ := List.mem_filter.mp hp'
    exact hunt_sw p' hmem (by simpa using hne_b)
  exact ⟨owned', hown'_sub, fun b hb => Or.inl (hown'_sub b hb),
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v' hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))⟩

/-- Preserve `ZlibInv` across a pure mutation of a non-stream, non-owned writable caller block `sb`. -/
theorem ZlibInv.mut_user_block_infback
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {sblk : Block}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hsb : m.blocks sb = some sblk) (hsperm : sblk.perm = .rw)
    (hsb_not_own : ¬ owned sb)
    (hno_stream : ∀ k, ¬ v.hasStream (.ptr sb 0) k)
    (heff : LocalEffect m m' os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun _ => False)) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  rcases hInv with ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hInv : ZlibInv prog gEnv m0 os0 v owned m os :=
    ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, 0, 112)] b ∧ ¬ False ∧ ¬ False := by
    intro b hm0b hne
    have hne_sb : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsb hsperm b hm0b hne
    exact ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm, id, id⟩
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm _ hro
    have hne_sb : b ≠ sb := fun heq => by subst heq; rw [hsb] at hbm; cases hbm; rw [hsperm] at hro; cases hro
    exact heff.2.2.1 b (by simp [hbm])
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm) id id
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned) (LocalEffect.to_osLocalEffect heff) hsw_old hgz hroG
    (fun _ => True) (fun _ => True)
    (fun p hp _ => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_ne_sb : p.1 ≠ sb := fun heq => by
        subst heq
        have hvmem : (p.1, p.2.kind) ∈ v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
        exact hno_stream p.2.kind ⟨p.1, rfl, hvmem⟩
      have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_ib hInv hp_inv
      refine ⟨⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hp_ne_sb hrb.symm, id, id, hp_ne_err, fun _ => rfl⟩,
        fun y hy => ⟨by
            rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
            exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_stream hp hy)),
          id, id,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hBase.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw' heq => ⟨id, fun _ => rfl, hp_not_win ibw' heq⟩,
        hp_not_own⟩)
    (fun gw hgw _ y hy => ⟨by
        rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
        exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_gz hgw hy)),
      id, id,
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hBase.errnoBlkEq),
      fun _ => rfl⟩)
  exact LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits hms hmg hnd_v hnd_all
    hown (fun p hp => hunt_sw p hp trivial) (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))

/-! ## 2. `inflateBackInit_` Proof & `ContractSafe` -/

private theorem readVal_i8_of_strlenAt_ib {tags : TypeEnv} {m : Mem} {vb : BlockId} {voff : Int64} {len : Nat}
    (hstr : m.strlenAt vb voff = some len) :
    ∃ u : UInt8, Sem.readVal tags m vb voff (.int .i8) =
      some (.int .i8 (BitVec.ofNat IntKind.i8.bits u.toNat)) := by
  unfold Mem.strlenAt at hstr
  cases hblk : m.blocks vb with
  | none => simp [hblk] at hstr
  | some blk =>
    simp only [hblk, bind, Option.bind, guard, failure, Alternative.failure,
      Bool.and_eq_true, decide_eq_true_eq] at hstr
    by_cases hbounds : 0 ≤ voff.toInt ∧ voff.toInt.toNat ≤ blk.size
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbounds)] at hstr
      rcases hbounds with ⟨hge0, _⟩
      unfold Mem.strlenAt.go at hstr
      by_cases hlt_sz : voff.toInt.toNat < blk.size
      · simp only [hlt_sz, ↓reduceDIte] at hstr
        cases hb0 : blk.bytes voff.toInt.toNat with
        | byte u =>
          refine ⟨u, ?_⟩
          unfold Sem.readVal Mem.readBytes
          have hin : Mem.inBounds blk voff 1 = true := by rw [inBounds_iff]; omega
          have hal : Mem.isAligned blk voff 1 = true := by
            unfold Mem.isAligned; simp [hge0, Nat.mod_one]
          simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits,
            hblk, hal, hin, Mem.decodeInt, guard, pure, bind, Option.bind, ↓reduceIte,
            Nat.div_self (by decide : 0 < 8), List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
          rw [hb0]
          unfold Mem.decodeInt.go; unfold Mem.decodeInt.go
          simp
        | _ => rw [hb0] at hstr; cases hstr
      · simp only [hlt_sz, ↓reduceDIte] at hstr; cases hstr
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbounds)] at hstr; cases hstr

def InflateBackInitPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (strmPtr winPtr verPtr : Val) (wb streamSz : BV32),
    args = [strmPtr, .int .i32 wb, winPtr, verPtr, .int .i32 streamSz] ∧
    (winPtr = .null ∨ ∃ wbid woff, winPtr = .ptr wbid woff) ∧
    OptCString m verPtr ∧
    (strmPtr = .null ∨
      ∃ sb, strmPtr = .ptr sb 0 ∧
        TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s") ∧
        readField? prog.tags m (.ptr sb 0) "z_stream_s" "zalloc" = some .null ∧
        readField? prog.tags m (.ptr sb 0) "z_stream_s" "zfree" = some .null ∧
        (winPtr = .null ∨ wb.toInt < 8 ∨ 15 < wb.toInt ∨
          (Writable m winPtr (2 ^ wb.toInt.toNat) ∧ PtrBlock winPtr ≠ some sb)))

def InflateBackInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (strmPtr winPtr verPtr : Val) (wb streamSz r : BV32),
    args = [strmPtr, .int .i32 wb, winPtr, verPtr, .int .i32 streamSz] ∧
    ret = .int .i32 r ∧
    ((r.toInt = 0 ∧ ∃ sb ibw,
        strmPtr = .ptr sb 0 ∧
        winPtr = .ptr ibw.winBid ibw.winOff ∧
        ibw.wbits = wb.toInt.toNat ∧
        (m.blocks ibw.stBid).isNone = true ∧
        (m0.blocks ibw.stBid).isNone = true ∧
        ibw.stBid ≠ os0.errnoBlk ∧
        ibw.stBid ≠ sb ∧
        InflateBackInv prog.tags m' (.ptr sb 0) ibw ∧
        LocalEffect m m' os os [(sb, 0, 112)] (fun _ => False) (fun b => b = ibw.stBid) (fun _ => False)) ∨
     (r.toInt ≠ 0 ∧
        (strmPtr = .null → LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)) ∧
        (∀ sb, strmPtr = .ptr sb 0 →
          LocalEffect m m' os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun _ => False))))

private def inflateBackInitAnn : AnnStmt :=
  annotateCStmt {} infbackTU_fn_inflateBackInit_.body

private theorem inflateBackInitAnn_erase :
    inflateBackInitAnn.erase = infbackTU_fn_inflateBackInit_.body :=
  erase_annotateCStmt {} infbackTU_fn_inflateBackInit_.body

private noncomputable def inflateBackInitSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (zcallocCallSpec h.base)

private theorem inflateBackInit_fail_ro
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {strmPtr winPtr verPtr : Val} {wb streamSz r : BV32}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hro : ROExt m m') (hne0 : r.toInt ≠ 0) :
    InflateBackInitPost prog gEnv m0 os0 m os
      [strmPtr, .int .i32 wb, winPtr, verPtr, .int .i32 streamSz] (.int .i32 r) m' os := by
  have heff := LocalEffect.of_roExt (os := os) hro
  exact ⟨rfl, hlib.roExt hro, strmPtr, winPtr, verPtr, wb, streamSz, r, rfl, rfl,
    Or.inr ⟨hne0, fun _ => heff, fun sb _ =>
      LocalEffect.mono (mr2 := [(sb, 0, 112)])
        (fun _ _ h => by rcases h with ⟨_, hm, _⟩; cases hm)
        (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h) heff⟩⟩

private theorem allocAt_zlib_version_byte0 {prog : Prog} (m : Mem) (sBid : BlockId)
    (hle_s : m.nextBlock ≤ sBid) (base_s : UInt64)
    (hsz_zv : "1.4.0.1-motley".utf8ByteSize + 1 < ptrDiffLimit) :
    let m_str := allocAt m sBid hle_s ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base_s
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) hsz_zv (by decide) (Nat.mod_one _)
    ROExt m m_str ∧
    (∃ blk, m_str.blocks sBid = some blk) ∧
    Sem.readVal prog.tags m_str sBid 0 (.const_ (.int .i8)) =
      some (.int .i8 (BitVec.ofNat IntKind.i8.bits 49)) := by
  intro m_str
  have hro_str : ROExt m m_str := by
    refine ⟨Nat.le_trans hle_s (Nat.le_succ _),
      fun b hb => allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle_s)),
      fun b blk hge hs => ?_⟩
    by_cases hbq : b = sBid
    · subst hbq; rw [allocAt_blocks_eq] at hs; cases hs; exact ⟨rfl, rfl⟩
    · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbq, m.fresh b hge] at hs; cases hs
  have hsb_eq : m_str.blocks sBid = some ⟨"1.4.0.1-motley".utf8ByteSize + 1, 1, .ro, .global, base_s,
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)), hsz_zv, by decide, Nat.mod_one _⟩ :=
    allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨hro_str, ⟨_, hsb_eq⟩, ?_⟩
  unfold Sem.readVal Mem.readBytes
  have hal1 : Mem.isAligned (⟨"1.4.0.1-motley".utf8ByteSize + 1, 1, .ro, .global, base_s,
      fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0), hsz_zv, by decide, Nat.mod_one _⟩ : Block) 0 1 = true := by
    unfold Mem.isAligned
    have h0i : (0 : Int64).toInt = 0 := by decide
    simp [h0i, Nat.mod_one]
  have hin1 : Mem.inBounds (⟨"1.4.0.1-motley".utf8ByteSize + 1, 1, .ro, .global, base_s,
      fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0), hsz_zv, by decide, Nat.mod_one _⟩ : Block) 0 1 = true := by
    rw [inBounds_iff]
    have h0i : (0 : Int64).toInt = 0 := by decide
    have h0n : (0 : Int64).toInt.toNat = 0 := by decide
    have h14 : "1.4.0.1-motley".utf8ByteSize = 14 := by decide
    dsimp only; omega
  simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits,
    hsb_eq, hal1, hin1, guard, ↓reduceIte, bind, Option.bind]
  decide

private theorem i8_toInt_i32_ext (u0 : UInt8) :
    (BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.i8.bits u0.toNat).toInt).toInt =
      (BitVec.ofNat IntKind.i8.bits u0.toNat).toInt := by
  have hi8_lo := BitVec.le_toInt (BitVec.ofNat IntKind.i8.bits u0.toNat)
  have hi8_hi := BitVec.toInt_lt (x := BitVec.ofNat IntKind.i8.bits u0.toNat)
  simp only [IntKind.bits] at hi8_lo hi8_hi ⊢
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le
    (by change -2147483648 ≤ (BitVec.ofNat 8 u0.toNat).toInt; omega)
    (by change (BitVec.ofNat 8 u0.toNat).toInt < 2147483648; omega)

private theorem inflateBackInit_zalloc_setup
    {prog : Prog} {gEnv : Env} {m0 m m_zf m_ca : Mem} {os0 os : OSState}
    {sb wbid stBid : BlockId} {woff : Int64} {wb : BV32}
    {vals1 : FieldVals} {w1 : List String} {stBlk : Block}
    (hok_i : StructLayoutOK prog.tags inflateStateSchema)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hwin_wr : Writable m (.ptr wbid woff) (2 ^ wb.toInt.toNat))
    (sh0 : SymHeap1 prog.tags m os m_zf os sb 0 zStreamSchema vals1 w1 (fun _ => False))
    (heff_m_zf : LocalEffect m m_zf os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun _ => False))
    (hst_none_zf : m_zf.blocks stBid = none)
    (hst_ge_zf : m_zf.nextBlock ≤ stBid)
    (hst_some : m_ca.blocks stBid = some stBlk)
    (hst_k : stBlk.kind = .heap) (hst_p : stBlk.perm = .rw)
    (hst_sz : stBlk.size = ((1 : BVU32).toNat * (8328 : BVU32).toNat) % 2 ^ 32)
    (hst_al : stBlk.align = 16) (hst_ba16 : stBlk.baseAddr.toNat % 16 = 0)
    (hoth_ca : ∀ b, b ≠ stBid → m_ca.blocks b = m_zf.blocks b) :
    (m.blocks stBid).isNone = true ∧
    (m0.blocks stBid).isNone = true ∧
    stBid ≠ os0.errnoBlk ∧
    stBid ≠ sb ∧
    wbid ≠ stBid ∧
    stBlk.size = 8328 ∧
    LocalEffect m_zf m_ca os os [] (fun _ => False) (fun b => b = stBid) (fun _ => False) ∧
    SymHeap2 prog.tags m_ca os m_ca os sb 0 zStreamSchema vals1 []
      stBid 0 inflateStateSchema FieldVals.empty [] (fun _ => False) := by
  have hst_lt_ca : stBid < m_ca.nextBlock :=
    Nat.lt_of_not_le fun hge => by rw [m_ca.fresh stBid hge] at hst_some; cases hst_some
  have hnext_ca : m_zf.nextBlock ≤ m_ca.nextBlock :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt hst_ge_zf hst_lt_ca)
  have hsz8328 : stBlk.size = 8328 := by
    have h1 : (1 : BVU32).toNat = 1 := by decide
    have h2 : (8328 : BVU32).toNat = 8328 := by decide
    rw [h1, h2] at hst_sz; omega
  have hst_ne_sb : stBid ≠ sb := by
    intro rfl; rcases sh0.sAt.cell with ⟨_, hs, _⟩; rw [hst_none_zf] at hs; cases hs
  have hst_none_m : (m.blocks stBid).isNone = true := by
    cases hbm : m.blocks stBid with
    | none => rfl
    | some _ =>
      exfalso
      have heq := heff_m_zf.2.2.1 stBid (by simp [hbm])
        (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hst_ne_sb hrb.symm) id id
      rw [heq, hbm] at hst_none_zf; cases hst_none_zf
  have hlib_zf := sh0.libGlobalsOk hlib
  have hst_none_m0 : (m0.blocks stBid).isNone = true := by
    cases hm0b : m0.blocks stBid with
    | none => rfl
    | some _ =>
      exfalso
      by_cases he : stBid = os0.errnoBlk
      · subst he; obtain ⟨_, heb, _⟩ := hlib_zf.2.2.errnoValid
        rw [hlib_zf.2.2.errnoBlkEq, hst_none_zf] at heb; cases heb
      · have heq := hlib_zf.2.2.roGlobals stBid (by simp [hm0b]) he
        rw [hst_none_zf, hm0b] at heq; cases heq
  have hst_ne_err : stBid ≠ os0.errnoBlk := by
    intro rfl; obtain ⟨_, heb, _⟩ := hlib_zf.2.2.errnoValid
    rw [hlib_zf.2.2.errnoBlkEq, hst_none_zf] at heb; cases heb
  have hst_ne_win : wbid ≠ stBid := by
    intro rfl; rcases hwin_wr with ⟨_, _, _, hpeq, hwb_m, _⟩; cases hpeq
    simp [hwb_m] at hst_none_m
  have hs1_ca : StructAt prog.tags m_ca sb 0 zStreamSchema true vals1 :=
    sh0.sAt.of_blocks_eq (hoth_ca sb hst_ne_sb.symm)
  have hhrw_ca : HeapRwBlock m_ca stBid 8328 8 := ⟨stBlk, hst_some, hst_k, hst_p, by rw [hsz8328]; decide, by omega⟩
  have hs2_ca : StructAt prog.tags m_ca stBid 0 inflateStateSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned hok_i hhrw_ca (fun blk hb => by
      rw [hst_some] at hb; cases hb
      have hba8 : stBlk.baseAddr.toNat % 8 = 0 := by omega
      have hal_i : inflateStateSchema.align = 8 := rfl
      have h0i : (0 : Int64).toInt = 0 := by decide
      unfold Mem.isAligned
      simp [hal_i, h0i, hba8])
  have heff_alloc : LocalEffect m_zf m_ca os os [] (fun _ => False) (fun b => b = stBid) (fun _ => False) := by
    refine ⟨hnext_ca, rfl,
      fun x hsx _ _ _ => hoth_ca x (fun h => by subst h; simp [hst_none_zf] at hsx),
      fun _ _ _ h _ => by rcases h with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h,
      fun _ h => False.elim h,
      fun x bx hnx hsx => ?_⟩
    by_cases hxs : x = stBid
    · subst hxs; rw [hst_some] at hsx; cases hsx
      exact ⟨hst_ge_zf, hst_lt_ca, Or.inr ⟨rfl, hst_k, hst_p⟩⟩
    · rw [hoth_ca x hxs, hnx] at hsx; cases hsx
  exact ⟨hst_none_m, hst_none_m0, hst_ne_err, hst_ne_sb, hst_ne_win, hsz8328, heff_alloc,
    SymHeap2.init (os := os) hst_ne_sb.symm hs1_ca hs2_ca⟩

private theorem inflateBackInit_post_ok
    {prog : Prog} {gEnv : Env} {m0 m m_zf m_ca m_end : Mem} {os0 os : OSState}
    {sb wbid vb stBid : BlockId} {woff voff : Int64} {wb streamSz : BV32}
    {sblk stBlk : Block} {vals1 : FieldVals} {w1 w2 : List String}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hsb : m.blocks sb = some sblk) (hsperm : sblk.perm = .rw)
    (hwb_ge8 : 8 ≤ wb.toInt) (hwb_le15 : wb.toInt ≤ 15)
    (hwin_wr : Writable m (.ptr wbid woff) (2 ^ wb.toInt.toNat))
    (hwin_ne_sb : wbid ≠ sb) (hst_ne_win : wbid ≠ stBid)
    (hst_none_m : (m.blocks stBid).isNone = true)
    (hst_none_m0 : (m0.blocks stBid).isNone = true)
    (hst_ne_err : stBid ≠ os0.errnoBlk) (hst_ne_sb : stBid ≠ sb)
    (hst_some : m_ca.blocks stBid = some stBlk)
    (hst_k : stBlk.kind = .heap) (hst_p : stBlk.perm = .rw)
    (hsz8328 : stBlk.size = 8328) (hst_al : stBlk.align = 16)
    (heff_m_zf : LocalEffect m m_zf os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun _ => False))
    (heff_alloc : LocalEffect m_zf m_ca os os [] (fun _ => False) (fun b => b = stBid) (fun _ => False))
    (sh2 : SymHeap2 prog.tags m_ca os m_end os sb 0 zStreamSchema
      (vals1.set "state" (.ptr stBid 0)) w1
      stBid 0 inflateStateSchema
      (((((((FieldVals.empty.set "dmax" (.int .u32 32768)).set "wbits"
        (.int .u32 (BitVec.ofInt IntKind.u32.bits wb.toInt))).set "wsize"
        (.int .u32 ((1#IntKind.u32.bits) <<< wb.toInt.toNat))).set
        "window" (.ptr wbid woff)).set "wnext" (.int .u32 0)).set "whave" (.int .u32 0)).set "sane" (.int .i32 1))
      w2 (fun _ => False))
    (hza : vals1 "zalloc" = some (Val.fnPtr "zcalloc"))
    (hzf : vals1 "zfree" = some (Val.fnPtr "zcfree"))
    (hop : vals1 "opaque" = some Val.null) :
    InflateBackInitPost prog gEnv m0 os0 m os
      [.ptr sb 0, .int .i32 wb, .ptr wbid woff, .ptr vb voff, .int .i32 streamSz]
      (.int .i32 0) m_end os := by
  have heff_ca_end : LocalEffect m_ca m_end os os [(sb, 0, 112)] (fun b => b = stBid) (fun _ => False) (fun _ => False) := by
    have hr : ((0 : Int64).toInt.toNat) = 0 := by decide
    simpa [hr, zStreamSchema, inflateStateSchema] using sh2.eff_range1_block2
  have heff_tot : LocalEffect m m_end os os [(sb, 0, 112)] (fun _ => False) (fun b => b = stBid) (fun _ => False) := by
    have h123 := (heff_m_zf.trans heff_alloc).trans heff_ca_end
    rcases h123 with ⟨hn, _, hp, hm, _, hal⟩
    refine ⟨hn, rfl, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
    · intro x hsx hnt _ _
      have hx_ne_st : x ≠ stBid := fun heq => by
        subst heq; rw [Option.isNone_iff_eq_none] at hst_none_m; rw [hst_none_m] at hsx; cases hsx
      exact hp x hsx
        (by simp only [List.append_nil, touchesBlock_append, not_or]; exact ⟨hnt, hnt⟩)
        (by
          rintro ((h | h | ⟨_, h⟩) | h | ⟨_, hns⟩)
          · exact h
          · exact h
          · exact h
          · exact hx_ne_st h
          · rcases hns with ⟨h, _⟩ | h; exact h; exact hx_ne_st h)
        (by rintro ((h | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h)
    · intro x bx hbx htm _
      have hx_ne_st : x ≠ stBid := fun heq => by subst heq; simp [hbx] at hst_none_m
      obtain ⟨bx', hbx', hmeta, hbytes⟩ := hm x bx hbx
        (htm.imp (by simp only [List.append_nil, touchesBlock_append]; exact Or.inl) False.elim)
        (by rintro ((h | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h)
      exact ⟨bx', hbx', hmeta, fun _ i hni => hbytes
        (by
          rintro ((h | h | ⟨_, h⟩) | h | ⟨_, hns⟩)
          · exact h
          · exact h
          · exact h
          · exact hx_ne_st h
          · rcases hns with ⟨h, _⟩ | h; exact h; exact hx_ne_st h)
        i (by simp only [List.append_nil, inMutRanges_append, not_or]; exact ⟨hni, hni⟩)⟩
    · intro x bx hnx hsx
      obtain ⟨hg, hlt, hdisj⟩ := hal x bx hnx hsx
      refine ⟨hg, hlt, hdisj.imp id fun ⟨ha, hk, hp'⟩ => ⟨?_, hk, hp'⟩⟩
      rcases ha with ⟨⟨h, _⟩ | h, _⟩ | h
      · exact False.elim h
      · exact h
      · exact False.elim h
  have hlib_end : LibGlobalsOk prog gEnv m0 os0 m_end os :=
    LocalEffect.to_libGlobalsOk hlib heff_tot (fun b hm0b hne => by
      have hne_sb : b ≠ sb := by
        intro heq; subst heq; rcases Option.isSome_iff_exists.mp hm0b with ⟨gblk, hg⟩
        have hro0 := hlib.2.1 b gblk hg hne
        have heqm := hlib.2.2.roGlobals b hm0b hne
        rw [hsb, hg] at heqm; cases heqm; rw [hsperm] at hro0; cases hro0.1
      exact ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm, id, id⟩)
  let ibw : InflateBackWitness :=
    { stBid := stBid, winBid := wbid, winOff := woff, wbits := wb.toInt.toNat }
  have hhrw_end : HeapRwBlock m_end stBid 8328 8 := by
    obtain ⟨blk2', hb2', hmeta, _⟩ := sh2.eff.2.2.2.1 stBid stBlk hst_some
      (Or.inl ⟨(stBid, 0, 8328), .tail _ (.head _), rfl⟩) sh2.notFreed2
    have hsz2 := hmeta.1
    have hal2 := hmeta.2.1
    exact ⟨blk2', hb2', hmeta.2.2.2.1.trans hst_k, hmeta.2.2.1.trans hst_p, by omega, by omega⟩
  have hwin_wr_end : Writable m_end (.ptr wbid woff) (2 ^ wb.toInt.toNat) := by
    rcases hwin_wr with ⟨_, _, wblk, hpeq, hwb_m, hwp, hwinb⟩; cases hpeq
    have heq_w := heff_tot.2.2.1 wbid (by simp [hwb_m])
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hwin_ne_sb hrb.symm) id id
    exact ⟨wbid, woff, wblk, rfl, heq_w.trans hwb_m, hwp, hwinb⟩
  have hwbits_val : (BitVec.ofInt 32 wb.toInt).toNat = ibw.wbits := by
    dsimp only [ibw]
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  have hwsize_val : ((1#32 : BitVec 32) <<< wb.toInt.toNat).toNat = 2 ^ ibw.wbits := by
    dsimp only [ibw]
    have hlt32 : 2 ^ wb.toInt.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : wb.toInt.toNat ≤ 15)) (by decide)
    rw [BitVec.toNat_shiftLeft, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt32]
  have hibw_inv : InflateBackInv prog.tags m_end (.ptr sb 0) ibw := by
    refine ⟨hhrw_end, by simp [PtrBlock, ibw, hwin_ne_sb.symm], hst_ne_win,
      by dsimp [ibw]; omega, by dsimp [ibw]; omega, hwin_wr_end,
      sh2.s1.readField?_eq (fld := "state"),
      sh2.s1.readField?_eq (fld := "zalloc") (hv := by simpa [FieldVals.set] using hza),
      sh2.s1.readField?_eq (fld := "zfree") (hv := by simpa [FieldVals.set] using hzf),
      ⟨.null, sh2.s1.readField?_eq (fld := "opaque") (hv := by simpa [FieldVals.set] using hop), Or.inl rfl⟩,
      sh2.s2.readField?_eq (fld := "window"),
      sh2.s2.readNatField?_u32 (fld := "wbits") (hn := hwbits_val),
      sh2.s2.readNatField?_u32 (fld := "wsize") (hn := hwsize_val),
      sh2.s2.readNatField?_u32 (fld := "wnext"),
      ⟨0, sh2.s2.readNatField?_u32 (fld := "whave"), Nat.zero_le _⟩,
      ?_,
      sh2.s2.readNatField?_u32 (fld := "dmax")⟩
    unfold readNatField?
    rw [sh2.s2.readField?_eq (fld := "sane") (v := .int .i32 1)]
    rfl
  exact ⟨rfl, hlib_end, .ptr sb 0, .ptr wbid woff, .ptr vb voff, wb, streamSz, 0, rfl, rfl,
    Or.inl ⟨rfl, sb, ibw, rfl, rfl, rfl, hst_none_m, hst_none_m0, hst_ne_err, hst_ne_sb, hibw_inv, heff_tot⟩⟩

private def inflateBackInitTailAnn : List AnnStmt :=
  match inflateBackInitAnn with
  | .block (_ :: _ :: _ :: rest) => rest
  | _ => []

private theorem inflateBackInitTail_vc {prog : Prog} {gEnv : Env} {m0 m m_str : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {sb wbid vb : BlockId} {woff voff : Int64} {wb streamSz : BV32} {k : ContPost}
    (hk : k.onReturn = InflateBackInitPost prog gEnv m0 os0 m os
      [.ptr sb 0, .int .i32 wb, .ptr wbid woff, .ptr vb voff, .int .i32 streamSz])
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hro_str : ROExt m m_str)
    (htc : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hza0 : readField? prog.tags m (.ptr sb 0) "z_stream_s" "zalloc" = some .null)
    (hzf0 : readField? prog.tags m (.ptr sb 0) "z_stream_s" "zfree" = some .null)
    (hwb_ge8 : 8 ≤ wb.toInt) (hwb_le15 : wb.toInt ≤ 15)
    (hwin_wr : Writable m (.ptr wbid woff) (2 ^ wb.toInt.toNat))
    (hwin_ne_sb : wbid ≠ sb) :
    vcStmtListGen true prog zlibPointerConfig (inflateBackInitSpecs h userExt).toContracts
      gEnv (.int .i32) k
      { regs := [("state", .undef, .ptr (.structTy "inflate_state")),
                 ("stream_size", .int .i32 streamSz, .int .i32),
                 ("version", .ptr vb voff, .ptr (.const_ (.int .i8))),
                 ("window", .ptr wbid woff, .ptr (.int .u8)),
                 ("windowBits", .int .i32 wb, .int .i32),
                 ("strm", .ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m_str, os := os }
      inflateBackInitTailAnn := by
  let fzca : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcallocCallSpec h.base
  have hctr_zca : (inflateBackInitSpecs h userExt).toContracts "zcalloc" = some fzca.toCallContract := by
    dsimp only [inflateBackInitSpecs]
    rw [SpecEnv.toContracts_apply, ← show (zcallocCallSpec h.base).sym = "zcalloc" from rfl,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  dsimp only [inflateBackInitTailAnn, inflateBackInitAnn, infbackTU_fn_inflateBackInit_,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux]
  rcases htc with ⟨_, _, sblk, hp_tc, hsb, hsperm, hsin, hsal⟩; cases hp_tc
  have hsb_lt : sb < m.nextBlock := Nat.lt_of_not_le fun hge => by rw [m.fresh sb hge] at hsb; cases hsb
  have hsb_str_eq : m_str.blocks sb = m.blocks sb := hro_str.2.1 sb hsb_lt
  have sh_m := ((SymHeap1.init (os := os)
    (TypedCell.to_structAt_empty hok_s ⟨sb, 0, sblk, rfl, hsb, hsperm, hsin, hsal⟩)).withField
    (fld := "zalloc") (by zlib_schema_field_tac)
    (readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hza0)).withField
    (fld := "zfree") (by zlib_schema_field_tac)
    (readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hzf0)
  have sh0 : SymHeap1 prog.tags m os m_str os sb 0 zStreamSchema _ [] (fun _ => False) :=
    ⟨sh_m.eff.step_roExt_gen hro_str, sh_m.notFreed, sh_m.sAt.of_blocks_eq hsb_str_eq, fun f hf hnw => by
      have hrw : Sem.readVal prog.tags m_str sb (Int64.ofInt ((0 : Int64).toInt + f.off)) f.ty =
          Sem.readVal prog.tags m sb (Int64.ofInt ((0 : Int64).toInt + f.off)) f.ty := by
        unfold Sem.readVal Mem.readBytes; rw [hsb_str_eq]
      exact hrw.trans (sh_m.unchanged f hf hnw)⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh0.sAt (by zlib_schema_field_tac) (by decide) ?_
  vc_steps
  symheap_write_null1 sh0 , "msg" , ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh0.sAt (by zlib_schema_field_tac)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  vc_steps
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  refine vcExprDiscard_assign_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh0.sAt (by zlib_schema_field_tac) (by decide) ?_
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_zcalloc ?_
  symheap_arrow_rhs1 sh0 , "zalloc" ,
    ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩ ,
    (.fnPtr "zcalloc")
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh0.sAt (by zlib_schema_field_tac) (by decide) ?_
  vc_steps
  symheap_write_null1 sh0 , "opaque" , ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩
  simp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
    List.drop_zero, List.take_zero, List.map_nil]
  rw [show ∀ mm : Mem, mm.freeStack [] = mm from fun mm => by cases mm; rfl]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh0.sAt (by zlib_schema_field_tac)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  vc_steps
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  refine vcExprDiscard_assign_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh0.sAt (by zlib_schema_field_tac) (by decide) ?_
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_zcfree ?_
  symheap_arrow_rhs1 sh0 , "zfree" ,
    ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩ ,
    (.fnPtr "zcfree")
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_step
  dsimp only [vcDiscardAssignVarCont, Sem.assignOpToBin?]
  rw [vcExprR_cast_mk, vcExprR_call_mk]
  unfold vcExprR; unfold vcExprR; unfold vcExprR
  rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh0.sAt (by zlib_schema_field_tac)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dsimp only [CTy.decay, CTy.unqual]
  change match (inflateBackInitSpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
  rw [hctr_zca]; dsimp only [CallSpec.toCallContract]; refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; try rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh0.sAt (by zlib_schema_field_tac)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  unfold vcCallArgs; vc_step
  have hsz_is : sizeofTy prog.tags (.structTy "inflate_state") = 8328 := hok_i.sizeEq
  rw [hsz_is]
  have hco_zca : Sem.coerceCallArgs sh0.mem fzca.paramTys fzca.variadic
      [(.null, .ptr .void), (.int .i32 (BitVec.ofInt IntKind.i32.bits 1), .int .i32),
       (.int .u64 (BitVec.ofNat IntKind.u64.bits 8328), .int .u64)] =
      some [.null, .int .u32 1, .int .u32 8328] := by
    have hp : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
    have hv : fzca.variadic = false := rfl
    rw [hp, hv]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; decide
  dsimp only [SymHeap1.mem] at hco_zca
  rw [hco_zca]; dsimp only
  refine ⟨⟨.null, 1, 8328, rfl, Or.inl rfl⟩, ?_⟩
  let m_zf := sh0.mem
  intro rv_ca m_ca os_ca ⟨hos_ca, hca_post⟩; subst os_ca
  have heff_m_zf : LocalEffect m m_zf os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun _ => False) := by
    have hr : ((0 : Int64).toInt.toNat) = 0 := by decide
    simpa [hr, zStreamSchema] using sh0.eff
  rcases hca_post with ⟨rfl, hro_ca, _⟩ |
    ⟨stBid, stBlk, rfl, hst_none_zf, hst_ge_zf, _, hst_some, hst_k, hst_p, hst_sz, hst_al, hst_ba16, _, _, hoth_ca⟩
  · vc_steps; refine ⟨Or.inl rfl, ?_⟩; vc_unfold_to_loop
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩; vc_unfold_to_loop
    rw [hk]
    exact ⟨⟨by decide, by decide⟩, rfl, (sh0.libGlobalsOk hlib).roExt hro_ca,
      .ptr sb 0, .ptr wbid woff, .ptr vb voff, wb, streamSz, BitVec.ofInt 32 (-4), rfl, rfl,
      Or.inr ⟨by decide, fun hbad => Val.noConfusion hbad, fun sb' hpt => (by
        injection hpt with h1 _; subst h1; exact heff_m_zf.step_roExt_gen hro_ca)⟩⟩
  · vc_steps; refine ⟨Or.inr ⟨stBid, 0, rfl⟩, ?_⟩; vc_unfold_to_loop
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    obtain ⟨hst_none_m, hst_none_m0, hst_ne_err, hst_ne_sb, hst_ne_win, hsz8328, heff_alloc, sh2⟩ :=
      inflateBackInit_zalloc_setup hok_i hlib hwin_wr sh0 heff_m_zf
        hst_none_zf hst_ge_zf hst_some hst_k hst_p hst_sz hst_al hst_ba16 hoth_ca
    vc_step
    refine vcExprDiscard_assign_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
      (by vc_lookup_reg_tac) (by decide) (by decide) rfl rfl sh2.s1 (by zlib_schema_field_tac) (by decide) ?_
    vc_steps
    symheap_arrow_rhs1 sh2 , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩ , (.ptr stBid 0)
    vc_step; symheap_write; vc_steps
    symheap_arrow_rhs2 sh2 , "dmax" , ⟨"dmax", 32, .int .u32, 4, 4⟩ , (.int .u32 32768)
    vc_step; symheap_write; vc_steps
    symheap_arrow_rhs2 sh2 , "wbits" , ⟨"wbits", 68, .int .u32, 4, 4⟩ ,
      (.int .u32 (BitVec.ofInt IntKind.u32.bits wb.toInt))
    vc_step; symheap_write; try rw [vcExprR_binary_mk]; vc_unfold_to_loop; vc_unfold_to_loop
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    symheap_arrow_rhs2 sh2 , "wsize" , ⟨"wsize", 72, .int .u32, 4, 4⟩ ,
      (.int .u32 ((1#IntKind.u32.bits) <<< wb.toInt.toNat))
    vc_step; symheap_write; vc_steps
    symheap_arrow_rhs2 sh2 , "window" , ⟨"window", 88, .ptr (.int .u8), 8, 8⟩ , (.ptr wbid woff)
    vc_step; symheap_write; vc_steps
    symheap_arrow_rhs2 sh2 , "wnext" , ⟨"wnext", 80, .int .u32, 4, 4⟩ , (.int .u32 0)
    vc_step; symheap_write; vc_steps
    symheap_arrow_rhs2 sh2 , "whave" , ⟨"whave", 76, .int .u32, 4, 4⟩ , (.int .u32 0)
    vc_step; symheap_write; vc_steps
    symheap_arrow_rhs2 sh2 , "sane" , ⟨"sane", 8312, .int .i32, 4, 4⟩ , (.int .i32 1)
    vc_unfold_to_loop; rw [hk]
    dsimp only [SymState.exitFn, List.map]
    rw [show ∀ mm : Mem, mm.freeStack [] = mm from fun mm => by cases mm; rfl]
    exact inflateBackInit_post_ok hlib hsb hsperm hwb_ge8 hwb_le15 hwin_wr hwin_ne_sb hst_ne_win
      hst_none_m hst_none_m0 hst_ne_err hst_ne_sb hst_some hst_k hst_p hsz8328 hst_al
      heff_m_zf heff_alloc sh2 rfl rfl rfl

private theorem inflateBackInit_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateBackInitSpecs h userExt)
      infbackTU_fn_inflateBackInit_ inflateBackInitAnn
      (InflateBackInitPre prog gEnv m0 os0) (InflateBackInitPost prog gEnv m0 os0) := by
  have hok_s := zStreamLayoutOK_of_init h
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, winPtr, verPtr, wb, streamSz, rfl, hwin_ptr, hver_opt, hst_or⟩
  dsimp only [infbackTU_fn_inflateBackInit_, inflateBackInitAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_logOr_mk]
  rcases hver_opt with rfl | ⟨vb, voff, vlen, rfl, hvstr⟩
  · vc_steps
    refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩,
      fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
    vc_steps
    exact ⟨⟨by decide, by decide⟩, inflateBackInit_fail_ro hlib (ROExt.refl m) (by decide)⟩
  · vc_steps
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    obtain ⟨u0, hru0⟩ := readVal_i8_of_strlenAt_ib (tags := prog.tags) hvstr
    try rw [vcExprR_binary_mk]; try rw [vcExprR_index_mk]; vc_steps
    have hadd0_v : evalPtrAdd zlibPointerConfig prog.tags m (.ptr vb voff) (.const_ (.int .i8)) 0 = some (.ptr vb voff) := by
      simp [evalPtrAdd, zlibPointerConfig]
    have hvblk_ex : ∃ blk, m.blocks vb = some blk := by
      unfold Mem.strlenAt at hvstr
      cases hvb : m.blocks vb with
      | none => simp [hvb] at hvstr
      | some _ => exact ⟨_, rfl⟩
    rw [hadd0_v]; dsimp only [vcReadHeapPlace]
    refine ⟨by decide, hvblk_ex, fun _ hp => False.elim (List.not_mem_nil hp), ?_⟩
    have hru0' : Sem.readVal prog.tags m vb voff (.const_ (.int .i8)) =
        some (.int .i8 (BitVec.ofNat IntKind.i8.bits u0.toNat)) := by simpa [Sem.readVal, CTy.unqual] using hru0
    rw [hru0']; dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual]
    try rw [vcExprR_index_mk]; try rw [vcExprR_strLit_mk]
    unfold vcStrLit
    have hsz_zv : "1.4.0.1-motley".utf8ByteSize + 1 < ptrDiffLimit := by decide
    refine ⟨hsz_zv, fun sBid hle_s base_s => ?_⟩
    have ⟨hro_str0, hsblk_ex0, hrv_zv0_0⟩ := allocAt_zlib_version_byte0 (prog := prog) m sBid hle_s base_s hsz_zv
    intro m_str_let
    generalize hm_str : m_str_let = m_str
    have hro_str : ROExt m m_str := hm_str ▸ hro_str0
    have hsblk_ex : ∃ blk, m_str.blocks sBid = some blk := hm_str ▸ hsblk_ex0
    have hrv_zv0 : Sem.readVal prog.tags m_str sBid 0 (.const_ (.int .i8)) =
        some (.int .i8 (BitVec.ofNat IntKind.i8.bits 49)) := hm_str ▸ hrv_zv0_0
    clear m_str_let hm_str hro_str0 hsblk_ex0 hrv_zv0_0
    vc_steps
    have hadd0_s : evalPtrAdd zlibPointerConfig prog.tags m_str (.ptr sBid 0) (.const_ (.int .i8)) 0 = some (.ptr sBid 0) := by
      simp [evalPtrAdd, zlibPointerConfig]
    rw [hadd0_s]; dsimp only [vcReadHeapPlace]
    refine ⟨by decide, hsblk_ex, fun _ hp => False.elim (List.not_mem_nil hp), ?_⟩
    rw [hrv_zv0]; vc_steps; unfold cmpOrd
    have hi8_ext := i8_toInt_i32_ext u0
    have h49_32 : (BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.i8.bits 49).toInt).toInt = 49 := by decide
    have h112_32 : (BitVec.ofInt IntKind.i32.bits (112 : Nat)).toInt = 112 := by decide
    by_cases hu0_49 : (BitVec.ofNat IntKind.i8.bits u0.toNat).toInt = 49
    · have hbne_u0 : ((BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.i8.bits u0.toNat).toInt).toInt !=
          (BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.i8.bits 49).toInt).toInt) = false := by
        rw [hi8_ext, hu0_49, h49_32]; decide
      simp only [hbne_u0]
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩⟩
      try rw [vcExprR_binary_mk]; vc_steps; try rw [vcExprR_cast_mk]; try rw [vcExprR_sizeOfTy_mk]
      have hsz_zs : sizeofTy prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) = 112 := by
        rw [← sizeofTy_unqual, show (CTy.typedef "z_stream" (.structTy "z_stream_s")).unqual = zStreamSchema.ty from rfl, hok_s.sizeEq]; rfl
      rw [hsz_zs]; vc_steps; try unfold cmpOrd
      by_cases hss112 : streamSz.toInt = 112
      · have hbne_ss : (streamSz.toInt != (BitVec.ofInt IntKind.i32.bits (112 : Nat)).toInt) = false := by
          rw [hss112, h112_32]; decide
        simp only [hbne_ss]
        refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩⟩
        rcases hst_or with rfl | ⟨sb, rfl, htc, hza0, hzf0, hwin_cond⟩
        · vc_steps
          exact ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, inflateBackInit_fail_ro hlib hro_str (by decide)⟩,
            fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩,
            fun hc => False.elim (hc (by decide))⟩
        · vc_steps; refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
          rcases hwin_ptr with rfl | ⟨wbid, woff, rfl⟩
          · vc_steps
            exact ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, inflateBackInit_fail_ro hlib hro_str (by decide)⟩,
              fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩,
              fun hc => False.elim (hc (by decide))⟩
          · vc_steps
            refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩⟩
            try rw [vcExprR_binary_mk]; vc_steps
            rw [show (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 from by decide]
            by_cases hlt8 : wb.toInt < 8
            · simp only [hlt8, decide_true, ↓reduceIte]
              exact ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, inflateBackInit_fail_ro hlib hro_str (by decide)⟩,
                fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
            · simp only [hlt8, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
              try rw [vcExprR_binary_mk]; vc_steps
              rw [show (BitVec.ofInt IntKind.i32.bits 15).toInt = 15 from by decide]
              by_cases hgt15 : wb.toInt > 15
              · simp only [hgt15, decide_true, ↓reduceIte]
                exact ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, inflateBackInit_fail_ro hlib hro_str (by decide)⟩,
                  fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
              · simp only [hgt15, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
                have hwb_ge8 : 8 ≤ wb.toInt := by omega
                have hwb_le15 : wb.toInt ≤ 15 := by change ¬ (15 < wb.toInt) at hgt15; omega
                obtain ⟨hwin_wr, hwin_ne_sb⟩ : Writable m (.ptr wbid woff) (2 ^ wb.toInt.toNat) ∧ wbid ≠ sb := by
                  rcases hwin_cond with hbad | hbad | hbad | ⟨hw, hne⟩
                  · cases hbad
                  · omega
                  · omega
                  · exact ⟨hw, fun heq => hne (by simp [PtrBlock, heq])⟩
                have htail := inflateBackInitTail_vc h userExt (k := {
                  normal := fun s' => InflateBackInitPost prog gEnv m0 os0 m os
                    [.ptr sb 0, .int .i32 wb, .ptr wbid woff, .ptr vb voff, .int .i32 streamSz]
                    .undef (s'.exitBlock 5 0).exitFn (s'.exitBlock 5 0).os
                  onBreak := fun _ => False
                  onContinue := fun _ => False
                  onReturn := fun rv m' os' => InflateBackInitPost prog gEnv m0 os0 m os
                    [.ptr sb 0, .int .i32 wb, .ptr wbid woff, .ptr vb voff, .int .i32 streamSz] rv m' os' })
                  rfl hlib hro_str htc hza0 hzf0 hwb_ge8 hwb_le15 hwin_wr hwin_ne_sb
                dsimp only [inflateBackInitTailAnn, inflateBackInitAnn, infbackTU_fn_inflateBackInit_,
                  annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux] at htail
                rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk] at htail
                exact htail
      · have hbne_ss : (streamSz.toInt != (BitVec.ofInt IntKind.i32.bits (112 : Nat)).toInt) = true := by
          rw [h112_32, bne_iff_ne]; exact hss112
        simp only [hbne_ss]
        exact ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, inflateBackInit_fail_ro hlib hro_str (by decide)⟩,
          fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
    · have hbne_u0 : ((BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.i8.bits u0.toNat).toInt).toInt !=
          (BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.i8.bits 49).toInt).toInt) = true := by
        rw [hi8_ext, h49_32, bne_iff_ne]; exact hu0_49
      simp only [hbne_u0]
      exact ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, inflateBackInit_fail_ro hlib hro_str (by decide)⟩,
        fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩

private theorem inflateBackInit_params_scalar :
    ∀ p ∈ infbackTU_fn_inflateBackInit_.params, isScalarPlaceTy p.ty = true := by
  intro p hp
  simp only [infbackTU_fn_inflateBackInit_, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem inflateBackInit_frame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      InflateBackInitPre prog gEnv m0 os0 m_clean os args →
      InflateBackInitPost prog gEnv m0 os0 m os args rv m' os' →
      ∃ mr mb allocB freedB,
        LocalEffect m m' os os' mr mb allocB freedB ∧
        ∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x := by
  rintro m_clean m m' os os' args rv bs hslot
    ⟨_, strm0, win0, ver0, wb0, ss0, rfl, _, _, hst0⟩
    ⟨hos, _, strm1, win1, ver1, wb1, ss1, r, hargs1, _, hor⟩
  subst hos
  injection hargs1 with h1 rest1; injection rest1 with _ rest2
  injection rest2 with _ rest3; injection rest3 with _ _
  subst h1
  rcases hor with ⟨_, sb, ibw, rfl, _, _, _, _, _, _, _, heff⟩ | ⟨_, hn_eff, hp_eff⟩
  · rcases hst0 with hbad | ⟨sb0, hpt, ⟨_, _, _, hpt2, hsb0, _⟩, _⟩
    · cases hbad
    injection hpt with h1; subst h1; cases hpt2
    refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, id⟩⟩
    rintro ⟨rg, hrg, hrx⟩; simp at hrg; subst hrg; rw [← hrx] at hx
    exact hslot.not_mem_of_some hsb0 hx
  · rcases hst0 with rfl | ⟨sb0, rfl, ⟨_, _, _, hpt2, hsb0, _⟩, _⟩
    · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False), hn_eff rfl,
        fun x _ => ⟨touchesBlock_nil x, id⟩⟩
    · cases hpt2
      refine ⟨_, _, _, _, hp_eff sb0 rfl, fun x hx => ⟨?_, id⟩⟩
      rintro ⟨rg, hrg, hrx⟩; simp at hrg; subst hrg; rw [← hrx] at hx
      exact hslot.not_mem_of_some hsb0 hx

private theorem inflateBackInit_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      InflateBackInitPost prog gEnv m0 os0 m0' os0' args rv m1 os' →
      InflateBackInitPost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  rintro m0' m1 m2 os0' os' args rv hle hblks
    ⟨hos, hlib, strm, win, ver, wb, ss, r, hargs, hret, hor⟩
  refine ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, strm, win, ver, wb, ss, r, hargs, hret, hor.imp ?_ ?_⟩
  · rintro ⟨hr0, sb, ibw, h1, h2, h3, h4, h5, h6, h7, hibw, heff⟩
    have hwin_m2 : Writable m2 (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) := by
      rcases hibw.2.2.2.2.2.1 with ⟨_, _, wblk, hp, hwb, hwp, hwinb⟩; cases hp
      exact ⟨ibw.winBid, ibw.winOff, wblk, rfl, (hblks ibw.winBid).trans hwb, hwp, hwinb⟩
    exact ⟨hr0, sb, ibw, h1, h2, h3, h4, h5, h6, h7,
      hibw.congr_blocks (hblks ibw.stBid) hwin_m2
        ⟨readField?_congr_block prog.tags (hblks sb), readField?_congr_block prog.tags (hblks sb),
         readField?_congr_block prog.tags (hblks sb), readField?_congr_block prog.tags (hblks sb)⟩,
      heff.post_ext hle hblks⟩
  · rintro ⟨hne0, hn_eff, hp_eff⟩
    exact ⟨hne0, fun hs => (hn_eff hs).post_ext hle hblks, fun sb hs => (hp_eff sb hs).post_ext hle hblks⟩

private theorem inflateBackInit_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      InflateBackInitPre prog gEnv m0 os0 m_clean os args →
      InflateBackInitPre prog gEnv m0 os0 m os args := by
  rintro m_clean m os args bs hslot ⟨hlib, strm, win, ver, wb, ss, rfl, hwin, hver, hst⟩
  refine ⟨hslot.libGlobalsOk hlib, strm, win, ver, wb, ss, rfl, hwin, hslot.optCString hver, hst.imp id ?_⟩
  rintro ⟨sb, rfl, htc, hza, hzf, hwcond⟩
  rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩; cases hpt
  exact ⟨sb, rfl, ⟨sb, 0, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
    hslot.readField?_of_some (by simp [hsb0]) hza,
    hslot.readField?_of_some (by simp [hsb0]) hzf,
    hwcond.imp id (fun h2 => h2.imp id (fun h3 => h3.imp id (fun ⟨hw, hne⟩ => ⟨hslot.writable hw, hne⟩)))⟩

private theorem inflateBackInit_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      (∀ x ∈ bs, ∀ blk, m.blocks x = some blk → blk.kind = .stack → m_after.blocks x = some blk) →
      InflateBackInitPre prog gEnv m0 os0 m_clean os args →
      InflateBackInitPost prog gEnv m0 os0 m os args rv m_after os' →
      InflateBackInitPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rintro m_clean m m_after os os' args rv bs hslot hstk
    ⟨hlib_c, strm0, win0, ver0, wb0, ss0, rfl, _, _, hst0⟩
    ⟨rfl, hlib_a, strm1, win1, ver1, wb1, ss1, r, hargs1, hret, hor⟩
  injection hargs1 with h1 rest1; injection rest1 with h2 rest2
  injection rest2 with h3 rest3; injection rest3 with h4 h5
  subst h1 h3; cases h2; cases h5
  refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, strm0, win0, ver1, wb0, ss0, r,
    by rw [h4], hret, hor.imp ?_ ?_⟩
  · rintro ⟨hr0, sb, ibw, rfl, hwin_eq, hwb_eq, hnm, hm0n, hne_err, hne_sb, hibw_a, heff⟩
    rcases hst0 with hbad | ⟨sb0, hpt, ⟨_, _, _, hpt2, hsb0, _⟩, _, _, hwcond⟩
    · cases hbad
    injection hpt with h1; subst h1; cases hpt2
    have hnot_sb := hslot.not_mem_of_some hsb0
    obtain ⟨_, hst_a, hstk_a, _⟩ := hibw_a.1
    obtain ⟨hnot_st, hdst⟩ := hslot.drop_blocks_eq_of_nonStack hstk hst_a (by rw [hstk_a]; decide)
    have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
    have hnm_c : (m_clean.blocks ibw.stBid).isNone = true := by
      rw [Option.isNone_iff_eq_none] at hnm ⊢
      exact (hslot.agree ibw.stBid hnot_st).symm.trans hnm
    have hwin_not : ibw.winBid ∉ bs := by
      rcases hwcond with hbad | hbad | hbad | ⟨⟨_, _, _, hpw, hwb0, _⟩, _⟩
      · rw [hwin_eq] at hbad; cases hbad
      · exfalso; have : 8 ≤ ibw.wbits := hibw_a.2.2.2.1; omega
      · exfalso; have : ibw.wbits ≤ 15 := hibw_a.2.2.2.2.1; omega
      · rw [hwin_eq] at hpw; cases hpw; exact hslot.not_mem_of_some hwb0
    have hwin_d : Writable (dropBlks m_after bs) (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) := by
      rcases hibw_a.2.2.2.2.2.1 with ⟨_, _, wblk_a, hpw, hwb_a, hwp, hwinb⟩; cases hpw
      exact ⟨ibw.winBid, ibw.winOff, wblk_a, rfl,
        (dropBlks_blocks_not_mem m_after bs hwin_not).trans hwb_a, hwp, hwinb⟩
    have hibw_d := hibw_a.congr_blocks (hdst.trans hst_a.symm) hwin_d
      ⟨readField?_congr_block prog.tags hdsb, readField?_congr_block prog.tags hdsb,
       readField?_congr_block prog.tags hdsb, readField?_congr_block prog.tags hdsb⟩
    exact ⟨hr0, sb, ibw, rfl, hwin_eq, hwb_eq, hnm_c, hm0n, hne_err, hne_sb, hibw_d,
      heff.post_drop hslot (fun _ _ hf => hf)⟩
  · rintro ⟨hne0, hn_eff, hp_eff⟩
    exact ⟨hne0, fun hs => (hn_eff hs).post_drop hslot (fun _ _ hf => hf),
      fun sb hs => (hp_eff sb hs).post_drop hslot (fun _ _ hf => hf)⟩

noncomputable def inflateBackInit_CoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      infbackTU_fn_inflateBackInit_
      (InflateBackInitPre prog gEnv m0 os0) (InflateBackInitPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateBackInitSpecs h userExt)
    infbackTU_fn_inflateBackInit_ inflateBackInitAnn
    (InflateBackInitPre prog gEnv m0 os0) (InflateBackInitPost prog gEnv m0 os0)
    h.prog_fns_inflateBackInit_ inflateBackInitAnn_erase
    inflateBackInit_params_scalar (Or.inl rfl)
    inflateBackInit_frame inflateBackInit_post_ext
    inflateBackInit_pre_mono inflateBackInit_post_drop
    (inflateBackInit_vcFn h userExt)

/-! ## 3. `inflateBackEnd` Proof & `ContractSafe` -/

def InflateBackEndPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧
    (strmPtr = .null ∨
      ∃ sb ibw, strmPtr = .ptr sb 0 ∧
        TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s") ∧
        InflateBackInv prog.tags m (.ptr sb 0) ibw ∧
        sb ≠ ibw.stBid ∧
        (m0.blocks ibw.stBid).isNone = true ∧ ibw.stBid ≠ os0.errnoBlk)

def InflateBackEndPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr r, args = [strmPtr] ∧ ret = .int .i32 r ∧
    ((strmPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ sb ibw, strmPtr = .ptr sb 0 ∧ r = 0 ∧
        InflateBackInv prog.tags m (.ptr sb 0) ibw ∧
        LocalEffect m m' os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun b => b = ibw.stBid)))

private def inflateBackEndAnn : AnnStmt :=
  annotateCStmt {} infbackTU_fn_inflateBackEnd.body

private theorem inflateBackEndAnn_erase :
    inflateBackEndAnn.erase = infbackTU_fn_inflateBackEnd.body :=
  erase_annotateCStmt {} infbackTU_fn_inflateBackEnd.body

private noncomputable def inflateBackEndSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (zcfreeCallSpec h.base)

private theorem inflateBackEnd_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateBackEndSpecs h userExt)
      infbackTU_fn_inflateBackEnd inflateBackEndAnn
      (InflateBackEndPre prog gEnv m0 os0) (InflateBackEndPost prog gEnv m0 os0) := by
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  have hctr_zcf : (inflateBackEndSpecs h userExt).toContracts "zcfree" = some fzcf.toCallContract := by
    dsimp only [inflateBackEndSpecs]
    rw [SpecEnv.toContracts_apply, ← show (zcfreeCallSpec h.base).sym = "zcfree" from rfl,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  have hok_s := zStreamLayoutOK_of_init h
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, rfl, hst_or⟩
  dsimp only [infbackTU_fn_inflateBackEnd, inflateBackEndAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  -- `if (strm == Z_NULL || strm->state == Z_NULL || strm->zfree == (free_func)0) return Z_STREAM_ERROR;`
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk,
    vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_logOr_mk]
  rcases hst_or with rfl | ⟨sb, ibw, rfl, htc, hibw, hne_sb_st, hm0_none, hne_err⟩
  · vc_steps
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    vc_steps
    exact ⟨⟨by decide, by decide⟩, rfl, hlib, .null, BitVec.ofInt 32 (-2), rfl, rfl,
      Or.inl ⟨rfl, by decide, ⟨Nat.le_refl _, fun _ => rfl⟩⟩⟩
  · obtain ⟨stblk0, hstb0, hstk0, _⟩ := hibw.1
    obtain ⟨op0, hs_op, hop_ok⟩ := hibw.2.2.2.2.2.2.2.2.2.1
    have sh_s : SymHeap1 prog.tags m os m os sb 0 zStreamSchema _ [] (fun _ => False) :=
      (((SymHeap1.init (os := os) (TypedCell.to_structAt_empty hok_s htc)).withField
        (fld := "state") (by zlib_schema_field_tac)
        (readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hibw.2.2.2.2.2.2.1)).withField
        (fld := "zfree") (by zlib_schema_field_tac)
        (readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hibw.2.2.2.2.2.2.2.2.1)).withField
        (fld := "opaque") (by zlib_schema_field_tac)
        (readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_op)
    vc_steps
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    symheap_read; vc_steps
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    try rw [vcExprR_binary_mk]
    symheap_read
    vc_unfold_to_loop
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    -- `ZFREE(strm, strm->state);`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard
    rw [vcExprR_call_mk]
    unfold vcExprR; unfold vcExprR; unfold vcExprR
    rw [vcExprR_arrow_paren]
    symheap_read
    dsimp only [CTy.decay, CTy.unqual]
    change match (inflateBackEndSpecs h userExt).toContracts "zcfree" with | none => False | some spec => _
    rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold vcCallArgs; rw [vcExprR_arrow_paren]; symheap_read
    unfold vcCallArgs; vc_step; symheap_read; vc_steps
    have hco_zcf : Sem.coerceCallArgs m fzcf.paramTys fzcf.variadic
        [(op0, .ptr .void), (.ptr ibw.stBid 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr ibw.stBid 0] := by
      have hp_zcf : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
      have hv_zcf : fzcf.variadic = false := rfl
      rw [hp_zcf, hv_zcf]
      rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
        simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
    rw [hco_zcf]; dsimp only
    refine ⟨⟨op0, .ptr ibw.stBid 0, rfl, hop_ok, Or.inr ⟨ibw.stBid, stblk0, rfl, hstb0, hstk0⟩⟩, ?_⟩
    intro rv_z m_z os_z hpo_z
    rcases hpo_z with ⟨_, hos_z, hzc⟩
    subst os_z
    rcases hzc with ⟨hbad, _⟩ | ⟨st', _, hpeq, _, _, hnext_z, hnone_z, hoth_z⟩
    · cases hbad
    injection hpeq with h1 _; subst h1
    have hs_z : StructAt prog.tags m_z sb 0 zStreamSchema true _ :=
      sh_s.sAt.of_blocks_eq (hoth_z sb hne_sb_st)
    have sh2 : SymHeap1 prog.tags m_z os m_z os sb 0 zStreamSchema _ [] (fun _ => False) :=
      SymHeap1.init (os := os) hs_z
    -- `strm->state = Z_NULL; return Z_OK;`
    symheap_write; vc_steps
    symheap_write_null1 sh2 , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
    vc_steps
    have heff_free : LocalEffect m m_z os os [] (fun _ => False) (fun _ => False) (fun b => b = ibw.stBid) := by
      refine ⟨hnext_z, rfl,
        fun b _ _ _ hnf => hoth_z b hnf,
        fun _ _ _ hm _ => by rcases hm with hm | hm; exact False.elim (touchesBlock_nil _ hm); exact False.elim hm,
        fun b hb => by subst hb; exact ⟨stblk0, hstb0, hstk0, hnone_z⟩,
        fun b bx hnm hsz => by
          by_cases hbst : b = ibw.stBid
          · subst hbst; rw [hnone_z] at hsz; cases hsz
          · rw [hoth_z b hbst, hnm] at hsz; cases hsz⟩
    have hr0 : ((0 : Int64).toInt.toNat) = 0 := by decide
    have heff2 : LocalEffect m_z sh2.mem os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun _ => False) := by
      simpa [hr0, zStreamSchema] using sh2.eff
    have heff_raw := heff_free.trans heff2
    have heff_tot : LocalEffect m sh2.mem os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun b => b = ibw.stBid) := by
      rcases heff_raw with ⟨hn, _, hp, hm, hfr, hal⟩
      refine ⟨hn, rfl, ?_, ?_, fun x hx => hfr x (Or.inl hx), ?_⟩
      · intro x hs hnt _ hnf
        exact hp x hs (by simpa using hnt) (by rintro (h | h | ⟨_, h⟩) <;> exact h) (by rintro (h | ⟨h, _⟩); exact hnf h; exact h)
      · intro x bx hbx htm hnf
        obtain ⟨bx', hbx', hmeta, hbytes⟩ := hm x bx hbx
          (htm.imp (by simp) False.elim)
          (by rintro (h | ⟨h, _⟩); exact hnf h; exact h)
        exact ⟨bx', hbx', hmeta, fun _ i hni => hbytes (by rintro (h | h | ⟨_, h⟩) <;> exact h) i (by simpa using hni)⟩
      · intro x bx hnx hsx
        obtain ⟨hg, hlt, hdisj⟩ := hal x bx hnx hsx
        exact ⟨hg, hlt, hdisj.imp id fun ⟨ha, _⟩ => by rcases ha with ⟨h, _⟩ | h <;> exact False.elim h⟩
    rcases htc with ⟨_, _, sblk0, hpt_tc, hsb0, hsperm0, _, _⟩; cases hpt_tc
    have hlib_end : LibGlobalsOk prog gEnv m0 os0 sh2.mem os :=
      LocalEffect.to_libGlobalsOk hlib heff_tot (fun b hm0b hne => by
        have hne_sb : b ≠ sb := by
          intro heq; subst heq; rcases Option.isSome_iff_exists.mp hm0b with ⟨gblk, hg⟩
          have hro0 := hlib.2.1 b gblk hg hne
          have heqm := hlib.2.2.roGlobals b hm0b hne
          rw [hsb0, hg] at heqm; cases heqm; rw [hsperm0] at hro0; cases hro0.1
        have hne_st : b ≠ ibw.stBid := fun heq => by
          subst heq; cases h0 : m0.blocks ibw.stBid <;> simp [h0] at hm0b hm0_none
        exact ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm, id, hne_st⟩)
    exact ⟨rfl, hlib_end, .ptr sb 0, 0, rfl, rfl, Or.inr ⟨sb, ibw, rfl, rfl, hibw, heff_tot⟩⟩

private theorem inflateBackEnd_params_scalar :
    ∀ p ∈ infbackTU_fn_inflateBackEnd.params, isScalarPlaceTy p.ty = true := by
  intro p hp; simp [infbackTU_fn_inflateBackEnd] at hp; subst hp; rfl

private theorem inflateBackEnd_frame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      InflateBackEndPre prog gEnv m0 os0 m_clean os args →
      InflateBackEndPost prog gEnv m0 os0 m os args rv m' os' →
      ∃ mr mb allocB freedB,
        LocalEffect m m' os os' mr mb allocB freedB ∧
        ∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x := by
  rintro m_clean m m' os os' args rv bs hslot
    ⟨_, sp0, rfl, hpre_or⟩ ⟨hos, _, sp1, r, hargs1, _, hpost_or⟩
  injection hargs1 with ha1; subst ha1 hos
  rcases hpost_or with ⟨rfl, _, hmu⟩ | ⟨sb, ibw, rfl, _, _, heff⟩
  · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
      LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
  · rcases hpre_or with hbad | ⟨sb0, _, hpt, ⟨_, _, _, hpt2, hsb0, _⟩, _⟩
    · cases hbad
    injection hpt with h1; subst h1; cases hpt2
    refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, id⟩⟩
    rintro ⟨rg, hrg, hrx⟩; simp at hrg; subst hrg; rw [← hrx] at hx
    exact hslot.not_mem_of_some hsb0 hx

private theorem inflateBackEnd_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      InflateBackEndPost prog gEnv m0 os0 m0' os0' args rv m1 os' →
      InflateBackEndPost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, r, hargs, hret, hor⟩
  exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, r, hargs, hret, hor.imp
    (fun ⟨h1, h2, hmu⟩ => ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩)
    (fun ⟨sb, ibw, h1, h2, hibw, heff⟩ => ⟨sb, ibw, h1, h2, hibw, heff.post_ext hle hblks⟩)⟩

private theorem inflateBackEnd_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      InflateBackEndPre prog gEnv m0 os0 m_clean os args →
      InflateBackEndPre prog gEnv m0 os0 m os args := by
  rintro m_clean m os args bs hslot ⟨hlib, sp, rfl, hor⟩
  refine ⟨hslot.libGlobalsOk hlib, sp, rfl, hor.imp id ?_⟩
  rintro ⟨sb, ibw, rfl, htc, hibw, hne, hm0, herr⟩
  rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩; cases hpt
  exact ⟨sb, ibw, rfl, ⟨sb, 0, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
    hslot.inflateBackInv (by simp [hsb0]) hibw, hne, hm0, herr⟩

private theorem inflateBackEnd_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      (∀ x ∈ bs, ∀ blk, m.blocks x = some blk → blk.kind = .stack → m_after.blocks x = some blk) →
      InflateBackEndPre prog gEnv m0 os0 m_clean os args →
      InflateBackEndPost prog gEnv m0 os0 m os args rv m_after os' →
      InflateBackEndPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rintro m_clean m m_after os os' args rv bs hslot _
    ⟨hlib_c, sp0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, r, hargs1, hret, hpost_or⟩
  injection hargs1 with ha1; subst ha1
  refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, r, rfl, hret, hpost_or.imp ?_ ?_⟩
  · rintro ⟨rfl, hrm2, hmu⟩; exact ⟨rfl, hrm2, hslot.drop_memBlocksUnchanged hmu⟩
  · rintro ⟨sb, ibw, rfl, hr0, hibw_m, heff⟩
    rcases hpre_or with hbad | ⟨sb0, ibw0, hpt, ⟨_, _, _, hpt2, hsb0, _⟩, hibw0, _⟩
    · cases hbad
    injection hpt with h1; subst h1; cases hpt2
    have hibw_eq := hibw_m.unique (hslot.inflateBackInv (by simp [hsb0]) hibw0)
    subst hibw_eq
    obtain ⟨_, hstb0, _⟩ := hibw0.1
    exact ⟨sb, ibw, rfl, hr0, hibw0,
      heff.post_drop hslot (fun b hb hfb => by subst hfb; exact hslot.not_mem_of_some hstb0 hb)⟩

noncomputable def inflateBackEndCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      infbackTU_fn_inflateBackEnd
      (InflateBackEndPre prog gEnv m0 os0) (InflateBackEndPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateBackEndSpecs h userExt)
    infbackTU_fn_inflateBackEnd inflateBackEndAnn
    (InflateBackEndPre prog gEnv m0 os0) (InflateBackEndPost prog gEnv m0 os0)
    h.prog_fns_inflateBackEnd inflateBackEndAnn_erase
    inflateBackEnd_params_scalar (Or.inl rfl)
    inflateBackEnd_frame inflateBackEnd_post_ext
    inflateBackEnd_pre_mono inflateBackEnd_post_drop
    (inflateBackEnd_vcFn h userExt)

end Zlib.Proof.InfbackInit

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof.InfbackInit

/-- Public API safety & bounded termination (`ContractSafe`) for `inflateBackInit_`. -/
theorem inflateBackInit__safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Infback.inflateBackInit__contract := by
  refine (inflateBackInit_CoreSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateBackInit_ rfl
    (fun p hp => by
      simp only [infbackTU_fn_inflateBackInit_, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, wb, win, ver, ss, rfl, _, ⟨wbBv, rfl⟩, hwin_ty, _, ⟨ssBv, rfl⟩⟩ := argsWellTyped_5 hawt
      rcases hcp with ⟨⟨hisr, hver⟩, hwin_req⟩
      refine ⟨hInv.toLibGlobalsOk, strm, win, ver, wbBv, ssBv, rfl, hwin_ty, hver, hisr.imp id ?_⟩
      rintro ⟨⟨sb, rfl⟩, htc, _, _, hza, hzf⟩
      refine ⟨sb, rfl, htc, hza, hzf, ?_⟩
      have hwb_i32 : (Int32.ofBitVec wbBv).toInt = wbBv.toInt := rfl
      rcases hwin_req with rfl | hlt8 | hgt15 | ⟨hw, _, hblk_ne, _⟩
      · exact Or.inl rfl
      · change decide (wbBv.toInt < 8) = true at hlt8
        exact Or.inr (Or.inl (of_decide_eq_true hlt8))
      · change decide (15 < wbBv.toInt) = true at hgt15
        exact Or.inr (Or.inr (Or.inl (of_decide_eq_true hgt15)))
      · refine Or.inr (Or.inr (Or.inr ⟨?_, hblk_ne⟩))
        have hshl : 1 <<< (Int32.ofBitVec wbBv).toNatClampNeg = 2 ^ wbBv.toInt.toNat := by
          simp only [Int32.toNatClampNeg, hwb_i32, Nat.shiftLeft_eq, Nat.one_mul]
        simpa [hshl] using hw)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, wb, win, ver, ss, rfl, _, ⟨wbBv, rfl⟩, _, _, ⟨ssBv, rfl⟩⟩ := argsWellTyped_5 hawt
  rcases hpo with ⟨rfl, _, strm1, win1, ver1, wb1, ss1, r, hargs1, rfl, hor⟩
  injection hargs1 with h1 rest1; injection rest1 with h2 rest2
  injection rest2 with h3 rest3; injection rest3 with h4 h5
  subst h1 h3 h4; cases h2; cases h5
  rcases hor with
    ⟨hr0, sb, ibw, rfl, hwin_eq, hwb_eq, hnm, hm0n, hne_err, hne_sb, hibw, heff0⟩ |
    ⟨hne0, hnull_eff, hptr_eff⟩
  · rcases hcp.1.1 with hbad | ⟨_, htc0, hdisj0, hno_st, _, _⟩
    · cases hbad
    have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
    have hwb_lo : 8 ≤ ibw.wbits := hibw.2.2.2.1
    have hwb_hi : ibw.wbits ≤ 15 := hibw.2.2.2.2.1
    have hwin_not_own : ¬ owned ibw.winBid := by
      rcases hcp.2 with hbad | hlt8 | hgt15 | ⟨_, hdisj_w, _, _⟩
      · rw [hwin_eq] at hbad; cases hbad
      · change decide (wbBv.toInt < 8) = true at hlt8
        have := of_decide_eq_true hlt8; omega
      · change decide (15 < wbBv.toInt) = true at hgt15
        have := of_decide_eq_true hgt15; omega
      · exact hdisj_w ibw.winBid (by simp [hwin_eq, PtrBlock])
    obtain ⟨owned', hown_iff, hownf, hInv'⟩ :=
      ZlibInv.add_inflateBack_stream hInv hno_st htc0 hsb_not_own hwin_not_own hibw
        ⟨hnm, hm0n, hne_err, hne_sb⟩ heff0
    have hr_z : Int32.ofBitVec r = 0 := by
      have : r = 0 := BitVec.eq_of_toInt_eq (by simpa using hr0)
      subst this; rfl
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [(sb, 0, 112)], (fun _ => False), (fun b => b = ibw.stBid), (fun _ => False),
      owned', v.addStream (.ptr sb 0) .inflateBack,
      LocalEffect.to_osLocalEffect heff0,
      (fun b _ htm => by
        rcases htm with ⟨rg, hrg, hrb⟩ | h | h
        · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb 0, .head _, rfl⟩))
        · exact False.elim h
        · exact False.elim h),
      (fun b ha => (hown_iff b).mpr (Or.inr ha)), hownf,
      by simp [Zlib.Infback.inflateBackInit__contract, hr_z],
      hInv'⟩
  · have hr_nz : Int32.ofBitVec r ≠ 0 := fun h0 => hne0 (by
      have : r = 0 := congrArg Int32.toBitVec h0
      subst this; rfl)
    rcases hcp.1.1 with rfl | ⟨⟨sb, rfl⟩, htc0, hdisj0, hno_st, _, _⟩
    · have heff_n := hnull_eff rfl
      have hro_n : ROExt m m' := by
        refine ⟨heff_n.1, fun b hlt => ?_, fun b blk hge hs => ?_⟩
        · cases hm : m.blocks b with
          | none =>
            cases hm' : m'.blocks b with
            | none => rfl
            | some blk' => exfalso; exact Nat.not_le_of_gt hlt (heff_n.2.2.2.2.2 b blk' hm hm').1
          | some _ => exact (heff_n.2.2.1 b (by simp [hm]) (touchesBlock_nil b) id id).trans hm
        · obtain ⟨_, _, hor'⟩ := heff_n.2.2.2.2.2 b blk (m.fresh b hge) hs
          exact hor'.elim id (fun ⟨hf, _⟩ => False.elim hf)
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_n,
        (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp [Zlib.Infback.inflateBackInit__contract, hr_nz],
        hInv.roExt hro_n⟩
    · have heff_p := hptr_eff sb rfl
      rcases htc0 with ⟨_, _, sblk0, hpt, hsb0, hp0, _, _⟩; cases hpt
      have hInv' := ZlibInv.mut_user_block_infback hInv hsb0 hp0 (hdisj0 sb rfl) hno_st heff_p
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(sb, 0, 112)], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_p,
        (fun b _ htm => by rcases htm with ⟨rg, hrg, hrb⟩ | h | h; (simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb 0, .head _, rfl⟩))); exact False.elim h; exact False.elim h),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp [Zlib.Infback.inflateBackInit__contract, hr_nz], hInv'⟩

/-- Public API safety & bounded termination (`ContractSafe`) for `inflateBackEnd`. -/
theorem inflateBackEnd_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Infback.inflateBackEnd_contract := by
  refine (inflateBackEndCoreSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateBackEnd rfl
    (fun p hp => by simp [infbackTU_fn_inflateBackEnd] at hp; subst hp; simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
      refine ⟨hInv.toLibGlobalsOk, strm, rfl, hcp.imp id ?_⟩
      rintro ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, _⟩
      simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
      obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
      cases sw with
      | deflate _ | inflate _ => cases hk
      | inflateBack ibw =>
        obtain ⟨hm0n, hne_err⟩ := hfr ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])
        exact ⟨sb, ibw, rfl, htc, hsw_inv,
          fun heq => hnot_sb (heq ▸ hsw_own ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])), hm0n, hne_err⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
  rcases hpo with ⟨rfl, _, strm1, r, hargs1, rfl, hor⟩; injection hargs1 with ha1; subst ha1
  rcases hor with ⟨rfl, hrm2, hmu⟩ | ⟨sb, ibw, rfl, rfl, hibw, heff0⟩
  · have hr_nz : Int32.ofBitVec r ≠ 0 := fun h0 => by have : r = 0 := congrArg Int32.toBitVec h0; subst this; cases hrm2
    exact ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r, [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by simp [Zlib.Infback.inflateBackEnd_contract, hr_nz], hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with hbad | ⟨⟨sb', hzp⟩, ⟨sb'', hpb, hhas⟩, htc0, hdisj0⟩; · cases hbad
    injection hzp with h1; subst h1; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | deflate _ | inflate _ => cases hk
    | inflateBack ibw0 =>
      have hibw_eq := hibw.unique hsw_inv; subst hibw_eq
      obtain ⟨owned', _, hownf, hInv'⟩ := ZlibInv.remove_inflateBack_stream hInv hhas htc0 (hdisj0 sb rfl) hibw heff0
      exact ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0, [(sb, 0, 112)], (fun _ => False), (fun _ => False), (fun b => b = ibw.stBid),
        owned', v.removeStream (.ptr sb 0), LocalEffect.to_osLocalEffect heff0,
        (fun b _ htm => by rcases htm with ⟨rg, hrg, hrb⟩ | h | rfl; (simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb 0, .head _, rfl⟩))); exact False.elim h; exact Or.inl (hsw_own ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList]))),
        (fun _ h => False.elim h), hownf,
        by simp [Zlib.Infback.inflateBackEnd_contract, show Int32.ofBitVec 0#IntKind.i32.bits = 0 from rfl], hInv'⟩

end Zlib.Proof
