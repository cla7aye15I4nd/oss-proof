import Zlib.Proof.Trees.Flush.Block.Done

/-!
# `_tr_flush_block` stage (vi): `init_block(s)` (`Zlib.Proof.TreesFlushBlockInit`)

`TfbArmDone m os dw sb soff m3` is the join predicate after the three-arm block choice (the
memory facts the arms must establish); `tfb_done_of_init` shows that `init_block` turns it into
`TfbDone` (plus the bit-capacity fact `TfbBits` needed by `bi_windup`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

/-- Remaining bit capacity of `pending_buf` (needed by `bi_windup`). -/
def TfbBits (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  ∀ (pend pbsz : Nat) (bv : Int),
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz →
    readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
    8 * (pend : Int) + bv ≤ 8 * (pbsz : Int)

/-- Join predicate after the block-choice arms (before `init_block`). -/
def TfbArmDone (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (m3 : Mem) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m3 os ∧
  (∃ s0 s3, m.blocks dw.stBid = some s0 ∧ m3.blocks dw.stBid = some s3 ∧ BlockMetaEq s0 s3 ∧
    s3.kind = .heap ∧ s3.perm = .rw ∧ 5968 ≤ s3.size ∧ s3.baseAddr.toNat % 8 = 0) ∧
  m3.blocks dw.winBid = m.blocks dw.winBid ∧
  m3.blocks dw.prevBid = m.blocks dw.prevBid ∧
  m3.blocks dw.headBid = m.blocks dw.headBid ∧
  (∀ fld ∈ tfbStrmFields,
    readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
  (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m3 (.ptr sb soff)) ∧
  PreservesOutsideRange m m3 sb soff 112 ∧
  (∀ fld ∈ tfbPostFields,
    readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
  (∀ fld ∈ tfbCoreFields,
    readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
  (∀ off ∈ tfbDescOffs, ∀ el,
    Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) (.ptr el) =
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.ptr el)) ∧
  TfbTreeRegion prog.tags m3 dw ∧ TfbPbufPart prog.tags m3 dw ∧ TfbBits prog.tags m3 dw ∧
  FramePreserved m m3 (fun b => b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid) ∧
  StackPostPreserved m m3 (fun b => b = sb) ∧
  NoHeapLeak m m3 (fun _ => False) ∧
  LocalEffect m m3 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
    (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

/-! ### Generic composition helpers -/

theorem tfb_le_trans_noAlloc {m1 m2 m3 : Mem} {os : OSState}
    {mr1 mr2 mr : List (BlockId × Nat × Nat)} {S1 S2 S : BlockId → Prop}
    (h12 : LocalEffect m1 m2 os os mr1 S1 (fun _ => False) (fun _ => False))
    (h23 : LocalEffect m2 m3 os os mr2 S2 (fun _ => False) (fun _ => False))
    (hmr1 : ∀ b i, InMutRanges mr1 b i → InMutRanges mr b i)
    (hmr2 : ∀ b i, InMutRanges mr2 b i → InMutRanges mr b i)
    (ht1 : ∀ b, TouchesBlock mr1 b → TouchesBlock mr b)
    (ht2 : ∀ b, TouchesBlock mr2 b → TouchesBlock mr b)
    (hs1 : ∀ b, S1 b → S b) (hs2 : ∀ b, S2 b → S b) :
    LocalEffect m1 m3 os os mr S (fun _ => False) (fun _ => False) := by
  rcases h12 with ⟨hn12, _, hp12, hm12, _, ha12⟩
  rcases h23 with ⟨hn23, _, hp23, hm23, _, ha23⟩
  refine ⟨Nat.le_trans hn12 hn23, rfl, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
  · intro b hs hnt hns _
    have heq12 := hp12 b hs (fun h => hnt (ht1 b h)) (fun h => hns (hs1 b h)) id
    exact (hp23 b (by rw [heq12]; exact hs) (fun h => hnt (ht2 b h)) (fun h => hns (hs2 b h)) id).trans heq12
  · intro b blk1 hb1 _ _
    have hs1_b : (m1.blocks b).isSome = true := by simp [hb1]
    have hex2 : ∃ blk2, m2.blocks b = some blk2 ∧ BlockMetaEq blk1 blk2 ∧
        (¬ S1 b → ∀ i, ¬ InMutRanges mr1 b i → blk2.bytes i = blk1.bytes i) := by
      by_cases htm1 : TouchesBlock mr1 b ∨ S1 b
      · exact hm12 b blk1 hb1 htm1 id
      · have hnot1 := not_or.mp htm1
        exact ⟨blk1, (hp12 b hs1_b hnot1.1 hnot1.2 id).trans hb1, BlockMetaEq.refl blk1, fun _ _ _ => rfl⟩
    obtain ⟨blk2, hb2, hmeta12, hby12⟩ := hex2
    have hex3 : ∃ blk3, m3.blocks b = some blk3 ∧ BlockMetaEq blk2 blk3 ∧
        (¬ S2 b → ∀ i, ¬ InMutRanges mr2 b i → blk3.bytes i = blk2.bytes i) := by
      by_cases htm2 : TouchesBlock mr2 b ∨ S2 b
      · exact hm23 b blk2 hb2 htm2 id
      · have hnot2 := not_or.mp htm2
        exact ⟨blk2, (hp23 b (by simp [hb2]) hnot2.1 hnot2.2 id).trans hb2, BlockMetaEq.refl blk2, fun _ _ _ => rfl⟩
    obtain ⟨blk3, hb3, hmeta23, hby23⟩ := hex3
    exact ⟨blk3, hb3, hmeta12.trans hmeta23, fun hns i hni =>
      (hby23 (fun h => hns (hs2 b h)) i (fun h => hni (hmr2 b i h))).trans
        (hby12 (fun h => hns (hs1 b h)) i (fun h => hni (hmr1 b i h)))⟩
  · intro b blk3 hn1 hb3
    cases hb2_opt : m2.blocks b with
    | some blk2 =>
      rcases ha12 b blk2 hn1 hb2_opt with ⟨hlo, hhi, hro2 | ⟨hf, _⟩⟩
      · by_cases htm2 : TouchesBlock mr2 b ∨ S2 b
        · obtain ⟨blk3', hb3', hmeta23, _⟩ := hm23 b blk2 hb2_opt htm2 id
          rw [hb3] at hb3'; cases hb3'
          exact ⟨hlo, Nat.lt_of_lt_of_le hhi hn23,
            Or.inl ⟨hmeta23.2.2.2.1.trans hro2.1, hmeta23.2.2.1.trans hro2.2⟩⟩
        · have hnot2 := not_or.mp htm2
          have heq23 := hp23 b (by simp [hb2_opt]) hnot2.1 hnot2.2 id
          rw [heq23, hb2_opt] at hb3; cases hb3
          exact ⟨hlo, Nat.lt_of_lt_of_le hhi hn23, Or.inl hro2⟩
      · exact False.elim hf
    | none =>
      rcases ha23 b blk3 hb2_opt hb3 with ⟨hlo2, hhi3, hro3 | ⟨hf, _⟩⟩
      · exact ⟨Nat.le_trans hn12 hlo2, hhi3, Or.inl hro3⟩
      · exact False.elim hf

theorem tfb_fp_trans {m1 m2 m3 : Mem} {S1 S2 : BlockSet}
    (h12 : FramePreserved m1 m2 S1) (h23 : FramePreserved m2 m3 S2) (hsub : ∀ b, S2 b → S1 b) :
    FramePreserved m1 m3 S1 := by
  refine ⟨fun b hs hn => ?_, fun b blk hn hs hna => ?_⟩
  · have e12 := h12.1 b hs hn
    exact (h23.1 b (by rw [e12]; exact hs) (fun h => hn (hsub b h))).trans e12
  · cases h2 : m2.blocks b with
    | none => exact h23.2 b blk h2 hs (fun h => hna (hsub b h))
    | some blk2 =>
      have e23 := h23.1 b (by simp [h2]) (fun h => hna (hsub b h))
      rw [e23, h2] at hs; cases hs
      exact h12.2 b blk hn h2 hna

theorem tfb_nhl_blkMut {m m3 m4 : Mem} {st : BlockId} {P : Nat → Prop}
    (h : NoHeapLeak m m3 (fun _ => False)) (hst : (m.blocks st).isSome = true)
    (hbm : BlkMut m3 m4 st P) : NoHeapLeak m m4 (fun _ => False) := by
  intro b blk hb hk
  by_cases he : b = st
  · subst he; exact Or.inl hst
  · rw [hbm.otherEq b he] at hb; exact h b blk hb hk

/-- `readNatField?` of an integer `internal_state` field from its raw `readVal`. -/
theorem tfb_readNat_of_readVal {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {stBid : BlockId}
    (fld : String) (fd : FieldDesc) (k : IntKind) (v : BitVec k.bits)
    (hfd : internalStateSchema.field? fld = some fd) (hku : fd.ty.unqual = .int k) (hk : k.signed = false)
    (hrv : Sem.readVal prog.tags m stBid (Int64.ofNat fd.off) (.int k) = some (.int k v)) :
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" fld = some v.toNat := by
  unfold readNatField? readField?
  have hfl : fieldLayout? prog.tags (.structTy "internal_state") fld = some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [h.prog_tags_eq, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  simp only [hfl, bind, Option.bind]
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  rw [hoff_eq]
  have hrv_fd : Sem.readVal prog.tags m stBid (Int64.ofNat fd.off) fd.ty = some (.int k v) := by
    unfold Sem.readVal at hrv ⊢; rw [hku]; exact hrv
  rw [hrv_fd]
  revert hk; clear hrv hrv_fd hku hfl hoff_eq hfd
  cases k <;> simp [IntKind.signed]

/-! ### `init_block` frame facts -/

def tfbInitNames : List String :=
  ["dyn_ltree", "dyn_dtree", "bl_tree", "sym_next", "opt_len", "static_len", "matches"]

theorem tfb_initBlock_field_disj {fd : FieldDesc} (hmem : fd ∈ internalStateSchema.fields)
    (hnf : fd.name ∉ tfbInitNames) {j : Nat} (hj : j < fd.sz) : ¬ InitBlockModByte (fd.off + j) := by
  have hdisj : ∀ f ∈ internalStateSchema.fields, f.name ∉ tfbInitNames →
      (f.off + f.sz ≤ 212 ∨ (212 + 4 * 573 ≤ f.off ∧ f.off + f.sz ≤ 2504) ∨
       (2504 + 4 * 61 ≤ f.off ∧ f.off + f.sz ≤ 2748) ∨
       (2748 + 4 * 39 ≤ f.off ∧ f.off + f.sz ≤ 5900) ∨
       (5904 ≤ f.off ∧ f.off + f.sz ≤ 5912) ∨ 5932 ≤ f.off) := by decide
  have hr := hdisj fd hmem hnf
  unfold InitBlockModByte
  rintro (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega

theorem tfb_post_not_init : ∀ fld ∈ tfbPostFields, fld ∉ tfbInitNames := by decide
theorem tfb_core_not_init : ∀ fld ∈ tfbCoreFields, fld ∉ tfbInitNames := by decide

theorem tfb_init_readField {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m3 m4 : Mem} {st : BlockId} {s3 : Block} {fld : String}
    (hs3 : m3.blocks st = some s3) (hbm : BlkMut m3 m4 st InitBlockModByte) (hnf : fld ∉ tfbInitNames) :
    readField? prog.tags m4 (.ptr st 0) "internal_state" fld =
      readField? prog.tags m3 (.ptr st 0) "internal_state" fld :=
  hbm.readField?_unchanged (internalStateLayoutOK_of_init h)
    (h.base.prog_tags_eq ▸ internalStateSchemaComplete) hs3
    (fun fd hfd hn j hj => tfb_initBlock_field_disj hfd (by rw [hn]; exact hnf) hj)

theorem tfb_init_readNat {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m3 m4 : Mem} {st : BlockId} {s3 : Block} {fld : String}
    (hs3 : m3.blocks st = some s3) (hbm : BlkMut m3 m4 st InitBlockModByte) (hnf : fld ∉ tfbInitNames) :
    readNatField? prog.tags m4 (.ptr st 0) "internal_state" fld =
      readNatField? prog.tags m3 (.ptr st 0) "internal_state" fld := by
  unfold readNatField?; rw [tfb_init_readField h hs3 hbm hnf]

theorem tfb_init_readInt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m3 m4 : Mem} {st : BlockId} {s3 : Block} {fld : String}
    (hs3 : m3.blocks st = some s3) (hbm : BlkMut m3 m4 st InitBlockModByte) (hnf : fld ∉ tfbInitNames) :
    readIntField? prog.tags m4 (.ptr st 0) "internal_state" fld =
      readIntField? prog.tags m3 (.ptr st 0) "internal_state" fld := by
  unfold readIntField?; rw [tfb_init_readField h hs3 hbm hnf]

theorem tfb_init_rv {tags : TypeEnv} {m3 m4 : Mem} {st : BlockId} {s3 : Block} {off : Nat} {ty : CTy}
    (hs3 : m3.blocks st = some s3) (hbm : BlkMut m3 m4 st InitBlockModByte) (hlt : off < 2 ^ 63)
    (hd : ∀ j < sizeofTy tags ty, ¬ InitBlockModByte (off + j)) :
    Sem.readVal tags m4 st (Int64.ofNat off) ty = Sem.readVal tags m3 st (Int64.ofNat off) ty :=
  hbm.readVal_nat_unchanged hs3 hlt hd

theorem tfb_init_hi {off j : Nat} (h : 2904 ≤ off + j) (h2 : off + j < 5900) : ¬ InitBlockModByte (off + j) := by
  unfold InitBlockModByte
  rintro (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega

/-- **`init_block` step.** `TfbArmDone` before `init_block(s)` gives `TfbDone` and `TfbBits` after. -/
theorem tfb_done_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m3 m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hne_win : dw.winBid ≠ dw.stBid) (hne_prev : dw.prevBid ≠ dw.stBid)
    (hne_head : dw.headBid ≠ dw.stBid) (hne_pbuf : dw.pbufBid ≠ dw.stBid) (hsb_ne : sb ≠ dw.stBid)
    (harm : TfbArmDone prog gEnv m0 os0 m os dw sb soff m3)
    (hpost : InitBlockPost prog m3 os [.ptr dw.stBid 0] .void m4 os) :
    TfbDone prog gEnv m0 os0 m os dw sb soff m4 ∧ TfbBits prog.tags m4 dw := by
  rcases harm with ⟨hlib3, ⟨s0, s3, hs0, hs3, hmeta03, hk3, _, _, _⟩, hwin, hprev, hhead, hstrm, hacc,
    hpor, hpostF, hcoreF, hdesc, htree, hpbuf, hbits, hfp, hspp, hnhl, heff⟩
  rcases hpost with ⟨_, _, st', harg, hbm, hfreqL, hfreqD, hfreqBl, hsn, hopt, hstat, hmat⟩
  have hst' : st' = dw.stBid := by injection harg with e; injection e with e1; exact e1.symm
  subst hst'
  obtain ⟨s4, hs4, hmeta34, _⟩ := hbm.blkRel s3 hs3
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz8 : sizeofTy prog.tags (.int .u8) = 1 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  have hrvhi : ∀ off (ty : CTy), sizeofTy prog.tags ty ≤ 8 → 2904 ≤ off → off + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty :=
    fun off ty _ hlo hhi => tfb_init_rv hs3 hbm (by omega) (fun j hj => tfb_init_hi (by omega) (by omega))
  have hsbeq := hbm.otherEq sb hsb_ne
  -- tree region
  rcases htree with ⟨⟨lmc, dmc, blmc, hl, hm, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩, h573, h61, h39, h16, h5308⟩
  have htree4 : TfbTreeRegion prog.tags m4 dw := by
    refine ⟨⟨lmc, dmc, blmc, hl, hm,
      (hrvhi 2912 _ (by rw [hsz32]; decide) (by decide) (by rw [hsz32]; decide)).trans r1,
      (hrvhi 2936 _ (by rw [hsz32]; decide) (by decide) (by rw [hsz32]; decide)).trans r2,
      (hrvhi 2960 _ (by rw [hsz32]; decide) (by decide) (by rw [hsz32]; decide)).trans r3,
      (tfb_init_readInt h hs3 hbm (by decide)).trans r4,
      (tfb_init_readInt h hs3 hbm (by decide)).trans r5, c1, c2, c3, c4⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨fc, dl, hfc, hdl⟩ := h573 i hi
      have hdl4 := (tfb_init_rv (tags := prog.tags) (ty := .int .u16) hs3 hbm (by omega) (fun j hj => by
        rw [hsz16] at hj; unfold InitBlockModByte
        rintro (⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hdl
      by_cases hi2 : i < 286
      · exact ⟨_, dl, hfreqL i hi2, hdl4⟩
      · exact ⟨fc, dl, (tfb_init_rv (tags := prog.tags) (ty := .int .u16) hs3 hbm (by omega) (fun j hj => by
          rw [hsz16] at hj; unfold InitBlockModByte
          rintro (⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hfc,
          hdl4⟩
    · intro i hi
      obtain ⟨fc, dl, hfc, hdl⟩ := h61 i hi
      have hdl4 := (tfb_init_rv (tags := prog.tags) (ty := .int .u16) hs3 hbm (by omega) (fun j hj => by
        rw [hsz16] at hj; unfold InitBlockModByte
        rintro (⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hdl
      by_cases hi2 : i < 30
      · exact ⟨_, dl, hfreqD i hi2, hdl4⟩
      · exact ⟨fc, dl, (tfb_init_rv (tags := prog.tags) (ty := .int .u16) hs3 hbm (by omega) (fun j hj => by
          rw [hsz16] at hj; unfold InitBlockModByte
          rintro (⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hfc,
          hdl4⟩
    · intro i hi
      obtain ⟨fc, dl, hfc, hdl⟩ := h39 i hi
      have hdl4 := (tfb_init_rv (tags := prog.tags) (ty := .int .u16) hs3 hbm (by omega) (fun j hj => by
        rw [hsz16] at hj; unfold InitBlockModByte
        rintro (⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hdl
      by_cases hi2 : i < 19
      · exact ⟨_, dl, hfreqBl i hi2, hdl4⟩
      · exact ⟨fc, dl, (tfb_init_rv (tags := prog.tags) (ty := .int .u16) hs3 hbm (by omega) (fun j hj => by
          rw [hsz16] at hj; unfold InitBlockModByte
          rintro (⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hfc,
          hdl4⟩
    · intro i hi
      obtain ⟨bv, hb⟩ := h16 i hi
      exact ⟨bv, (hrvhi (2976 + 2 * i) _ (by rw [hsz16]; decide) (by omega) (by rw [hsz16]; omega)).trans hb⟩
    · intro i hi
      obtain ⟨bv, hb⟩ := h5308 i hi
      exact ⟨bv, (hrvhi (5308 + i) _ (by rw [hsz8]; decide) (by omega) (by rw [hsz8]; omega)).trans hb⟩
  -- pending_buf part
  have hpb4 : m4.blocks dw.pbufBid = m3.blocks dw.pbufBid := hbm.otherEq _ hne_pbuf
  have hsn4 := tfb_readNat_of_readVal h (m := m4) (stBid := dw.stBid) "sym_next" _ .u32 0#32 fd_sym_next rfl rfl hsn
  have hopt4 := tfb_readNat_of_readVal h (m := m4) (stBid := dw.stBid) "opt_len" _ .u64 0#64 fd_opt_len rfl rfl hopt
  have hstat4 := tfb_readNat_of_readVal h (m := m4) (stBid := dw.stBid) "static_len" _ .u64 0#64 fd_static_len rfl rfl hstat
  have hmat4 := tfb_readNat_of_readVal h (m := m4) (stBid := dw.stBid) "matches" _ .u32 0#32 fd_matches rfl rfl hmat
  rcases hpbuf with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf,
    biValid, biUsed, pblk, f1, f2, f3, f4, f5, f6, _, f8, _, _, _, f12, f13, f14,
    d1, d2, d3, d4, _, d6, d7, d8, d9, d10, d11, d12, hpblk, hpk, hpp, hpsz, hpal, hby, _⟩
  have hlb4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf :=
    (tfb_init_readNat h hs3 hbm (by decide)).trans f1
  have hpbuf4 : TfbPbufPart prog.tags m4 dw :=
    ⟨litBuf, pbufSize, pOutOff, pending, 0, symEnd, 0, 0, 0, biBuf, biValid, biUsed, pblk,
      hlb4, (tfb_init_readNat h hs3 hbm (by decide)).trans f2,
      (tfb_init_readField h hs3 hbm (by decide)).trans f3, (tfb_init_readField h hs3 hbm (by decide)).trans f4,
      (tfb_init_readNat h hs3 hbm (by decide)).trans f5, (tfb_init_readField h hs3 hbm (by decide)).trans f6,
      hsn4, (tfb_init_readNat h hs3 hbm (by decide)).trans f8, hopt4, hstat4, hmat4,
      (tfb_init_readNat h hs3 hbm (by decide)).trans f12, (tfb_init_readInt h hs3 hbm (by decide)).trans f13,
      (tfb_init_readInt h hs3 hbm (by decide)).trans f14,
      d1, d2, d3, d4, Nat.zero_le _, d6, d7, d8, d9, d10, d11, d12, hpb4.trans hpblk, hpk, hpp, hpsz, hpal, hby,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hsymt4 : DeflateSymTreeInv prog.tags m4 dw :=
    ⟨litBuf, 0, 0, 0, pblk, hlb4, hsn4, hopt4, hstat4, hpb4.trans hpblk, rfl, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero _),
      fun i hi => hfreqL i hi, fun i hi => hfreqD i hi, fun i hi => hfreqBl i hi⟩
  refine ⟨⟨hbm.libGlobalsOk hs3 hk3 hlib3, fun s0' hs0' => ?_,
    (hbm.otherEq _ hne_win).trans hwin, (hbm.otherEq _ hne_prev).trans hprev,
    (hbm.otherEq _ hne_head).trans hhead,
    fun fld hf => (readField?_congr_block prog.tags hsbeq).trans (hstrm fld hf),
    fun ha => (hacc ha).congr_block hsbeq,
    hpor.trans (PreservesOutsideRange.of_blocks_eq hsbeq),
    fun fld hf => (tfb_init_readField h hs3 hbm (tfb_post_not_init fld hf)).trans (hpostF fld hf),
    fun fld hf => (tfb_init_readField h hs3 hbm (tfb_core_not_init fld hf)).trans (hcoreF fld hf),
    fun off hoff el => by
      have hlo : 2904 ≤ off ∧ off ≤ 2968 := by
        simp only [tfbDescOffs, List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrvhi off _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8) hlo.1 (by rw [sizeofTy_ptr]; omega)).trans (hdesc off hoff el),
    htree4, hpbuf4, hsymt4, hmat4, hsn4,
    tfb_fp_trans hfp hbm.to_framePreserved (fun b hb => Or.inr (Or.inl hb)),
    (hspp.trans (hbm.to_stackPostPreserved hs3 hk3)).mono (fun b hb => hb.elim id False.elim),
    tfb_nhl_blkMut hnhl (by simp [hs0]) hbm,
    tfb_le_trans_noAlloc heff (hbm.to_localEffect hs3) (fun _ _ hh => hh)
      (fun b i hh => absurd hh (inMutRanges_nil b i)) (fun _ hh => hh)
      (fun b hh => absurd hh (touchesBlock_nil b)) (fun _ hh => hh) (fun b hb => Or.inl hb)⟩, ?_⟩
  · rw [hs0] at hs0'; cases hs0'
    have hm := hmeta03.trans hmeta34
    exact ⟨s4, hs4, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  · intro pend pbsz bv e1 e2 e3
    exact hbits pend pbsz bv ((tfb_init_readNat h hs3 hbm (by decide)).symm.trans e1)
      ((tfb_init_readNat h hs3 hbm (by decide)).symm.trans e2) ((tfb_init_readInt h hs3 hbm (by decide)).symm.trans e3)

end Zlib.Proof.TreesFlushBlock
