import Zlib.Proof.GzreadPubGets18

/-! # `gzgets` loop body, statements 8–13 (semantic part): `GzrpGSegDHyp` (`Zlib.Proof.GzreadPubGets19`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_gets_segD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {cm : CallContract}
    (hcm : contracts "memcpy" = some cm) (hsym : cm.sym = "memcpy") (hret : cm.retTy = .ptr .void)
    (hpt : cm.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64]) (hva : cm.variadic = false)
    (HCM : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → MemcpyPre mS osS args →
      cm.pre mS osS args ∧ ∀ rv m' os', cm.post mS osS args rv m' os' → MemcpyPost mS osS args rv m' os') :
    GzrpGSegDHyp prog gEnv m0 os0 strict contracts LA := by
  intro S0 gz b o bv j eolV mm oss gw2 xh k kb G hxh hk1 hkx hkl hpos hinv heol hbud KB
  rw [gzrp_gets_drop7]
  obtain ⟨hr0, hj, ho0, h2, ⟨gw1, S1, hg1, F1⟩, S2, hg2, c1, c2, ⟨blk, hbk, hrw, hsz⟩, hap, hsk, _, hpb, _⟩ := G
  dsimp only at hbk hap hsk hpb c1 c2 F1 S2 hrw hsz
  have hxh0 := hxh
  rw [← hg2] at hxh0
  obtain ⟨sz, ob, oblk, xOff, _, hsz31, hout, hob, hosz, hnxt, hxle, hbytes⟩ :=
    gzrd_xnext_facts S2.2.1 S2.2.2.1 hxh0 (by omega)
  obtain ⟨x, hx⟩ := gzrd_pos_exists S2.2.1
  have hok_x := gzFileLayoutOK_of_init h
  have hxh32 : xh < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hxh0
  obtain ⟨hx1, hx2, hxrv⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hx
  have hhrv := (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hxh0).2
  have hnrv := readVal_of_readField?_schema hok_x rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hnxt
  have hrwR := S2.2.1.2.1
  obtain ⟨_, _, _, hpathR⟩ := S2.2.1.2.2.1
  have hsat0 := gzState_to_structAt_empty h hrwR hpathR
  have hsxR := (((by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags mm gw2.gzBid 0 gzFileSchema true
    FieldVals.empty).withField (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hxrv).withField
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hnrv).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) hhrv
  rw [hg2] at hsxR
  rw [hg2] at hx
  have hxk : x + k ≤ 2 ^ 63 - 1 := hpos x hx
  have hxi : (BitVec.ofInt IntKind.i64.bits x).toInt = x := gzrd_i64_toInt hx1 hx2
  have hr : IntKind.i64.inRange ((BitVec.ofInt IntKind.i64.bits x).toInt + k) = true := by
    rw [hxi]; exact gzrd_i64_inRange hx1 hxk
  have hgzmem : gw2.gzBid ∈ gw2.ownedList := by simp [GzWitness.ownedList]
  have hobown : ob ∈ gw2.ownedList := by simp [GzWitness.ownedList, hout]
  have hbgz : b ≠ gz := fun e => hap (Or.inl (by rw [e, ← hg2]; exact hgzmem))
  have hbob : b ≠ ob := fun e => hap (Or.inl (by rw [e]; exact hobown))
  have hobgz : ob ≠ gz := fun e => by
    have hnd := S2.2.1.1
    rw [← hg2] at e; subst e
    simp [GzWitness.ownedList, hout] at hnd
  have hrd := gzrd_xnext_readable hob hosz hsz31 hxle hbytes
  have hbl := block_size_lt_2_63 blk
  have hjk : j + k ≤ bv.toInt.toNat - 1 := by omega
  have hxo : (Int64.ofNat (o.toInt.toNat + j)).toInt = ((o.toInt.toNat + j : Nat) : Int) :=
    gzrp_i64_ofNat_toInt (by omega)
  have hwr : Writable mm (.ptr b (Int64.ofNat (o.toInt.toNat + j))) k := by
    refine ⟨b, _, blk, rfl, hbk, hrw, ?_⟩
    rw [inBounds_iff, hxo]; simp only [Int.toNat_natCast]; constructor <;> omega
  have hk32 : k < 2 ^ 32 := by omega
  have hn64 : (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 k)).toNat = k := by
    show (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  obtain ⟨bytes, bblk', hbb', _, hinb, hrb, hblen, hconcr, hmpre⟩ :=
    memcpy_pre_of_readable_writable (os := oss) hrd hkx hwr (Ne.symm hbob) hn64
  rw [hbk] at hbb'; cases hbb'
  have hL32 : bv.toInt.toNat - 1 - j < 2 ^ 32 := by have := BitVec.toInt_lt (x := bv); omega
  have POST : ∀ rv mM osM, cm.post mm oss [.ptr b (Int64.ofNat (o.toInt.toNat + j)), .ptr ob (Int64.ofNat xOff),
      .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 k))] rv mM osM →
      osM = oss ∧ (∀ x, x ≠ b → mM.blocks x = mm.blocks x) ∧ ∃ bblkM : Block, mM.blocks b = some bblkM ∧
        BlockWrittenAt blk bblkM (Int64.ofNat (o.toInt.toNat + j)) bytes ∧ mm.nextBlock ≤ mM.nextBlock := by
    intro rv mM osM hpo
    obtain ⟨bd, bs, od, os_, n', hargsM, -, hos, hnbM, hother, hwM⟩ := (HCM _ _ _ hbud hmpre).2 rv mM osM hpo
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsM
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hnn⟩ := hargsM
    cases hnn
    obtain ⟨bblkM, hbM, hwa⟩ := hwM blk bytes hbk hrb
    exact ⟨hos, hother, bblkM, hbM, hwa, hnbM⟩
  have hinb' : ((o.toInt.toNat + j : Nat) : Int) + k ≤ blk.size := by
    rw [inBounds_iff, hxo] at hinb; simp only [Int.toNat_natCast] at hinb; omega
  refine gzrp_copy_vc (xh := xh) (xOff := xOff) (bblk := blk) h hcm hsym hret hpt hva hsxR
    (by simp [FieldVals.set]) (by simp [FieldVals.set]) (by simp [FieldVals.set]; try rfl) hr hbgz hbob hobgz hob
    (by omega) hinb' hk32 hkl hL32
    (HCM _ _ _ hbud hmpre).1
    (fun rv mM osM hpo => by
      obtain ⟨hos, hother, bblkM, hbM, hwa, _⟩ := POST rv mM osM hpo
      exact ⟨hos, hother, bblkM, hbM, hwa.1.1⟩)
    (fun rv mM mN mH m4 off' hpo hmutN hmutH hmut4 hs4 hoff' => ?_)
  obtain ⟨_, hother, bblkM, hbM, hwa, hnbM⟩ := POST rv mM oss hpo
  obtain ⟨hmutA, _, -⟩ := memcpy_post_facts hblen hconcr hbk hinb hnbM hother hbM hwa
  have hgzM : mM.blocks gz = mm.blocks gz := hother gz (Ne.symm hbgz)
  have hgzM' : mM.blocks gw2.gzBid = mm.blocks gw2.gzBid := by rw [hg2]; exact hgzM
  have hcong : ∀ {tP : Bool}, GzStateInvBase tP true true prog.tags gEnv mm gw2 →
      GzStateInvBase tP true true prog.tags gEnv mM gw2 := fun hI =>
    GzStateInvBase.congr_blocks (fun x hx => hother x (fun he => hap (Or.inl (he ▸ hx))))
      (fun x blk' hb1' _ hp' => hother x (fun he => by subst he; rw [hbk] at hb1'; cases hb1'; rw [hrw] at hp'; cases hp'))
      hI
  have effA : OSLocalEffect mm mM oss oss
      [(b, (Int64.ofNat (o.toInt.toNat + j)).toInt.toNat, (Int64.ofNat (o.toInt.toNat + j)).toInt.toNat + k)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr mm oss _) hmutA (by rw [hbk]; rfl) (.head _) (Nat.le_refl _)
      (Nat.le_refl _)
  have FA := gzrd_frozenStep_of_gzBuf S2 effA (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr rfl)
    ⟨blk, hbk, hrw⟩ hap (hcong S2.2.1) (by rw [readIntField?_congr_block prog.tags hgzM']; exact S2.2.2.1)
    (S2.2.2.2.2.2.congr_block hgzM' rfl)
  have SM := gzrd_stepPre_of_post FA.1
  obtain ⟨gzb, hgzb, _, _, _, _⟩ := hrwR
  have hgbM : mM.blocks gz = some gzb := hgzM.trans (by rw [← hg2]; exact hgzb)
  obtain ⟨gzbN, hgzbN, _, _⟩ := hmutN.2.2 gzb hgbM
  obtain ⟨gzbH, hgzbH, _, _⟩ := hmutH.2.2 gzbN hgzbN
  have effB0 : OSLocalEffect mM m4 oss oss (gzrdCopyMr gz) (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem (OSLocalEffect.step_range_mem (OSLocalEffect.step_range_mem
      (OSLocalEffect.refl_mr mM oss _) hmutN (by rw [hgbM]; rfl) (.head _) (by decide) (by decide))
      hmutH (by rw [hgzbN]; rfl) (.head _) (by decide) (by decide))
      hmut4 (by rw [hgzbH]; rfl) (.head _) (by decide) (by decide)
  have effB : OSLocalEffect mM m4 oss oss (gzrdCopyMr gw2.gzBid) (fun _ => False) (fun _ => False)
      (fun _ => False) := by rw [hg2]; exact effB0
  have hxM : readIntField? prog.tags mM (.ptr gw2.gzBid 0) "gzFile_s" "pos" = some x := by
    rw [readIntField?_congr_block prog.tags hgzM', hg2]; exact hx
  have hhvM : readNatField? prog.tags mM (.ptr gw2.gzBid 0) "gzFile_s" "have" = some xh := by
    rw [readNatField?_congr_block prog.tags hgzM', hg2]; exact hxh
  have hskM : readIntField? prog.tags mM (.ptr gw2.gzBid 0) "gz_state" "skip" = some 0 := by
    rw [readIntField?_congr_block prog.tags hgzM', hg2]; exact hsk
  have hnxM : readField? prog.tags mM (.ptr gw2.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) := by
    rw [readField?_congr_block prog.tags hgzM']; exact hnxt
  have hpos4 : readIntField? prog.tags m4 (.ptr gw2.gzBid 0) "gzFile_s" "pos" = some (x + k) := by
    rw [hg2]
    exact hs4.readIntField?_i64 rfl (by gz_schema_field_tac)
      (bv := BitVec.ofInt 64 (BitVec.ofInt 64 x + BitVec.ofNat 64 k).toInt)
      (by simp only [FieldVals.set, beq_self_eq_true, ↓reduceIte]; rfl) (gzrd_i64_addk_toInt hk32 hx1 hxk)
  have hkle : BitVec.ofNat 32 k ≤ BitVec.ofNat 32 xh := by
    show (BitVec.ofNat 32 k).toNat ≤ (BitVec.ofNat 32 xh).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxh32, Nat.mod_eq_of_lt hk32]; exact hkx
  have hhv4 : readNatField? prog.tags m4 (.ptr gw2.gzBid 0) "gzFile_s" "have" = some (xh - k) := by
    rw [hg2]; unfold readNatField?
    rw [gzrd_structAt_readField (v := Val.int .u32 (BitVec.ofNat 32 xh - BitVec.ofNat 32 k)) hs4 rfl gzrd_field_x_have
      (by simp [FieldVals.set])]
    show some ((BitVec.ofNat 32 xh - BitVec.ofNat 32 k).toNat) = some (xh - k)
    rw [BitVec.toNat_sub_of_le hkle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxh32,
      Nat.mod_eq_of_lt hk32]
  have hnx4 : readField? prog.tags m4 (.ptr gw2.gzBid 0) "gzFile_s" "next" =
      some (.ptr ob (Int64.ofNat (xOff + k))) := by
    rw [hg2]; exact gzrd_structAt_readField hs4 rfl gzrd_field_x_next (by simp [FieldVals.set])
  have hnext' : ∀ ob' xOff', readField? prog.tags mM (.ptr gw2.gzBid 0) "gzFile_s" "next" =
      some (.ptr ob' (Int64.ofNat xOff')) →
      readField? prog.tags m4 (.ptr gw2.gzBid 0) "gzFile_s" "next" = some (.ptr ob' (Int64.ofNat (xOff' + k))) := by
    intro ob' xOff' he
    rw [hnxM] at he
    simp only [Option.some.injEq, Val.ptr.injEq] at he
    obtain ⟨rfl, he2⟩ := he
    rw [hnx4, gzrd_ofNat_shift he2]
  obtain ⟨B4f, hmode4, hskip4⟩ := gzrd_copyWrite_base (tP := false) h SM.1 SM.2.1 SM.2.2.1 SM.2.2.2.1 effB hxM hhvM
    hskM hpos4 hhv4 hnext' hkx (by omega) hxk
  have B4t := (gzrd_copyWrite_base (tP := true) h SM.1 (hcong hinv) SM.2.2.1 SM.2.2.2.1 effB hxM hhvM hskM hpos4
    hhv4 hnext' hkx (by omega) hxk).1
  have hgz_ne_err : gw2.gzBid ≠ oss.errnoBlk := by
    rw [S2.1.2.2.errnoBlkEq]; exact (S2.2.2.2.1 _ hgzmem).2
  have hgbM' : mM.blocks gw2.gzBid = some gzb := by rw [hg2]; exact hgbM
  have hsafe4 := gzStrmMsgSafe_of_osLocalEffect h effB hgbM' hgz_ne_err id rfl
    (fun r hr _ => by rcases gzrdCopyMr_mem hr with rfl; (dsimp only; omega)) SM.2.2.2.2.2
  have FB := frozenGzReadStepPost_of_gzOnly SM effB (fun r hr => by rcases gzrdCopyMr_mem hr with rfl; rfl) B4f hmode4
    hsafe4
  have hown0 : ∀ x ∈ gw1.ownedList, (S0.mem.blocks x).isSome = true := fun x hx => by
    obtain ⟨blk0, h1, _⟩ := S1.2.1.owned_heap x hx; rw [h1]; rfl
  have hown2 : ∀ x ∈ gw2.ownedList, (mm.blocks x).isSome = true := fun x hx => by
    obtain ⟨blk0, h1, _⟩ := S2.2.1.owned_heap x hx; rw [h1]; rfl
  have FT := gzrd_frozenStep_mono (Y := fun x => x = b)
    (fun x hx => by rcases hx with (h1 | h1) | h1; exact h1; exact h1; exact h1.elim)
    (gzrd_frozenStep_trans hown0 (gzrd_frozenStep_trans hown0 F1 FA) FB)
  have hb4 : m4.blocks b = some bblkM :=
    (hmut4.2.1 b hbgz).trans ((hmutH.2.1 b hbgz).trans ((hmutN.2.1 b hbgz).trans hbM))
  have hmetaM := hwa.1
  have hoffE : off' = Int64.ofNat (o.toInt.toNat + (j + k)) := by
    apply Int64.toInt_inj.mp
    rw [hoff', gzrp_i64_ofNat_toInt (by omega)]; push_cast; omega
  have hA : GzrpGAtP prog gEnv m0 os0 S0
      (gzrpGStO gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k)) (.int .u32 (BitVec.ofNat 32 (bv.toInt.toNat - 1 - j - k)))
        off' m4 oss) gz b o bv (j + k) eolV (.int .u32 (BitVec.ofNat 32 k)) := by
    refine ⟨hr0, ?_, by omega, ho0, h2, gw1, gw2, S1, hg1, FT, B4t, c1, c2,
      ⟨bblkM, hb4, hmetaM.2.2.1.trans hrw, by have := hmetaM.1; omega⟩, by rw [← hg2]; exact hskip4, rfl⟩
    show gzrpGRegsF gz b o bv eolV _ _ off' = _
    rw [hoffE, show bv.toInt.toNat - 1 - j - k = bv.toInt.toNat - 1 - (j + k) by omega]
  exact KB.1 _ (j + k) eolV _ (by omega) heol hA

/-- **`H_gzgets`** from the inflate bundle alone. -/
theorem gzrp_gzgets_safeF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract :=
  gzrp_gzgets_safeD h hi
    (gzrp_gets_segD h rfl rfl rfl rfl rfl (fun _ _ _ _ hp => ⟨hp, fun _ _ _ hq => hq⟩))
    (gzrp_gets_segD h rfl rfl rfl rfl rfl (fun _ _ _ hb hp => ⟨⟨hb rfl, hp⟩, fun _ _ _ hq => hq⟩))

end Zlib.Proof.GzreadPub
