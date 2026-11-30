import Zlib.Proof.Gzread.Rd.Loop.Loop46
import Zlib.Proof.Deflate.WinHelpers

/-! # `gz_read` loop: the copy arm `{ if (x.have < n) n = x.have; memcpy(buf, x.next, n); x.next += n;
x.have -= n; if (state->err) err = -1; }` with the accounting and the back edge (`Zlib.Proof.GzreadRdLoop47`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_structAt_readField {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals) (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem gzrd_preserves_of_mut {m m' : Mem} {b : BlockId} {off : Int64} {len lo hi : Nat}
    (h : MemMutRange m m' b lo hi) (h0 : 0 ≤ off.toInt) (hlo : off.toInt.toNat ≤ lo) (hhi : hi ≤ off.toInt.toNat + len) :
    PreservesOutsideRange m m' b off len := by
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · obtain ⟨blk', h1, ⟨hs, ha, hp, hk, hba⟩, _⟩ := h.2.2 blk hb
    exact ⟨blk', h1, hs, ha, hp, hk, hba⟩
  · obtain ⟨blk', h1, _, hby⟩ := h.2.2 blk hb
    exact ⟨blk', h1, fun i hi => hby i (by omega)⟩

theorem gzrd_ofNat_shift {a b k : Nat} (h : Int64.ofNat a = Int64.ofNat b) :
    Int64.ofNat (a + k) = Int64.ofNat (b + k) := by
  rw [Int64.ofNat_add, Int64.ofNat_add, h]

theorem gzrd_absurd_max {x : Int} {k xh r : Nat} (h1 : x + k ≤ 2 ^ 63 - 1) (h2 : 2 ^ 63 - 1 = x)
    (hk : k = min xh r) (hx : xh ≠ 0) (hr : r ≠ 0) : False := by omega

theorem gzrd_min_ne {k xh r : Nat} (hk : k = min xh r) (hx : xh ≠ 0) (hr : r ≠ 0) : k ≠ 0 := by omega

theorem gzrd_sub_lt {a k : Nat} (hk : k ≠ 0) (hle : k ≤ a) : a - k < a := by omega

theorem gzrd_sum_sub {a b c k : Nat} (h : a + b = c) (hk : k ≤ b) : (a + k) + (b - k) = c := by omega

theorem gzrd_read_copyArm {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {cm : CallContract}
    (hcm : contracts "memcpy" = some cm) (hsym : cm.sym = "memcpy") (hret : cm.retTy = .ptr .void)
    (hpt : cm.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64]) (hva : cm.variadic = false)
    (HCM : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → MemcpyPre mS osS args → cm.pre mS osS args)
    (HCMP : ∀ mS osS args rv m' os', cm.post mS osS args rv m' os' → MemcpyPost mS osS args rv m' os') :
    GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => ∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0 ∧
        r.toNat ≠ 0) (gzrdCopyArm :: gzrdAcct) := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut hrR hle hpos hgz hP
  obtain ⟨xh, hxh, hx0, hr0⟩ := hP
  have hb1 : strict = true → os1.readBudget.isSome = true := fun hs =>
    hHR.2.2.2.1 (E.2.2.2.2.2.2.2.2.1 (hbud hs))
  have hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true := gzrd_own_isSome E.2.2.2.2.1
  have S := hHR.1
  obtain ⟨sz, ob, oblk, xOff, hszF, hsz31, hout, hob, hosz, hnxt, hxle, hbytes⟩ :=
    gzrd_xnext_facts S.2.1 S.2.2.1 hxh hx0
  obtain ⟨x, hx⟩ := gzrd_pos_exists S.2.1
  have hok_x := gzFileLayoutOK_of_init h
  have hok_g := gzStateLayoutOK_of_init h
  have hxh32 : xh < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hxh
  obtain ⟨hx1, hx2, hxrv⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hx
  have hhrv := (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hxh).2
  have hnrv := readVal_of_readField?_schema hok_x rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hnxt
  have hrwR := S.2.1.2.1
  obtain ⟨plen, _, _, hpathR⟩ := S.2.1.2.2.1
  have hsat0 := gzState_to_structAt_empty h hrwR hpathR
  have hsxR := (((by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags mR gw1.gzBid 0 gzFileSchema true
    FieldVals.empty).withField (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hxrv).withField
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hnrv).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) hhrv
  rw [hgz] at hsxR
  obtain ⟨sblkR, hsbR, _, hskR, _⟩ := hHR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgzbid : gw.gzBid ≠ bid := by
    obtain ⟨blk, h1, h2, _⟩ := S.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
    rw [← hgz]; exact gzrd_ne_of_stack h1 hsbR hskR (by rw [h2]; decide)
  have hobown : ob ∈ gw1.ownedList := by simp [GzWitness.ownedList, hout]
  have hobbid : ob ≠ bid := by
    obtain ⟨blk, h1, h2, _⟩ := S.2.1.owned_heap ob hobown
    exact gzrd_ne_of_stack h1 hsbR hskR (by rw [h2]; decide)
  have hd := hHR.2.2.2.2.2.2.2.2.2.2.2.1
  have hbgz : bb ≠ gw.gzBid := fun he => hd (Or.inl (by rw [he, ← hgz]; simp [GzWitness.ownedList]))
  have hbid : bb ≠ bid := fun he => hd (Or.inr (Or.inr (Or.inr he)))
  have hbob : bb ≠ ob := fun he => hd (Or.inl (by rw [he]; exact hobown))
  have hne : gw.gzBid ≠ os1.errnoBlk := by
    rw [← hgz, S.1.2.2.errnoBlkEq]; exact (S.2.2.2.1 gw1.gzBid (by simp [GzWitness.ownedList])).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, errv, _, _, _, _, _, _, _, _, _, _, _, _, f11, _⟩ := S.2.1
  rw [vcStmtListGen_cons_mk, vcStmtGen_block_cons_mk]
  refine gzrd_copy_s1 h hHR.2.2.2.2.2.2.2.2.2.2.2.2.1 hrR hsxR (by simp [FieldVals.set]; rfl) hxh32
    (fun mR1 k hs1 hk1 hkmin hmut1 => ?_)
  have hR1 : ∀ b, b ≠ bid → mR1.blocks b = mR.blocks b := hmut1.2.1
  have hgz1 : mR1.blocks gw.gzBid = mR.blocks gw.gzBid := hR1 _ hgzbid
  have hsx1 := hsxR.of_blocks_eq hgz1
  have hrw1 : HeapRwBlock mR1 gw.gzBid 248 8 := by
    obtain ⟨g, hg, hk, hp, hs, ha⟩ := hrwR; rw [hgz] at hg
    exact ⟨g, hgz1.trans hg, hk, hp, hs, ha⟩
  have hpath1 : readField? prog.tags mR1 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw1.pathBid 0) := by
    rw [readField?_congr_block prog.tags hgz1, ← hgz]; exact hpathR
  have herr1 : readIntField? prog.tags mR1 (.ptr gw.gzBid 0) "gz_state" "err" = some errv := by
    rw [readIntField?_congr_block prog.tags hgz1, ← hgz]; exact f11
  have hob1 : mR1.blocks ob = some oblk := (hR1 ob hobbid).trans hob
  have hkxh : k.toNat ≤ xh := by omega
  have hkr : k.toNat ≤ r.toNat := by omega
  have hrl : r.toNat ≤ lenC.toNat := Nat.le_trans hle (Nat.min_le_left _ _)
  have hxle1 : xOff + k.toNat ≤ oblk.size := by omega
  have hrd1 := gzrd_xnext_readable hob1 hosz hsz31 hxle hbytes
  obtain ⟨b', o', bblk, hp', hbbR, hbrw, hbin⟩ := hHR.2.2.2.2.2.2.2.2.2.2.1
  cases hp'
  have hbb1 : mR1.blocks bb = some bblk := (hR1 bb hbid).trans hbbR
  have hwr1 : Writable mR1 (.ptr bb boffC) k.toNat := by
    refine ⟨bb, boffC, bblk, rfl, hbb1, hbrw, ?_⟩
    simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbin ⊢
    exact ⟨hbin.1, Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hkr hrl) _) hbin.2⟩
  have hn64 : (BitVec.setWidth IntKind.u64.bits k).toNat = k.toNat := by
    show (BitVec.setWidth 64 k).toNat = k.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
  obtain ⟨bytes, bblk', hbb1', hbperm, hinb, hrb, hblen, hconcr, hmpre⟩ :=
    memcpy_pre_of_readable_writable (os := os1) hrd1 hkxh hwr1 (Ne.symm hbob) hn64
  rw [hbb1] at hbb1'; cases hbb1'
  refine gzrd_copy_rest h hcm hsym hret hpt hva hs1 hk1 hsx1 (by simp [FieldVals.set]) (by simp [FieldVals.set]; rfl)
    hrw1 hpath1 herr1 hne hbgz hbid hbob hgzbid hob1 hxle1 (HCM _ _ _ hb1 hmpre) (HCMP _ _ _)
    (fun rv mM mN mH e hPm hother hmutN hmutH hsH => ?_)
  -- memcpy facts
  obtain ⟨bd, bs, od, os_, n', hargsM, -, -, hnbM, -, hwM⟩ := hPm
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsM
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hnn⟩ := hargsM
  cases hnn
  obtain ⟨bblkM, hbM, hwa⟩ := hwM bblk bytes hbb1 hrb
  obtain ⟨hmutA, hrdA, -⟩ := memcpy_post_facts hblen hconcr hbb1 hinb hnbM hother hbM hwa
  have hgzM : mM.blocks gw.gzBid = mR1.blocks gw.gzBid := hother _ (Ne.symm hbgz)
  have hbidM : mM.blocks bid = mR1.blocks bid := hother _ (Ne.symm hbid)
  have hbidH : mH.blocks bid = mR1.blocks bid :=
    (hmutH.2.1 bid (Ne.symm hgzbid)).trans ((hmutN.2.1 bid (Ne.symm hgzbid)).trans hbidM)
  have hbbN : mN.blocks bb = mM.blocks bb := hmutN.2.1 bb hbgz
  have hbbH : mH.blocks bb = some bblkM := (hmutH.2.1 bb hbgz).trans (hbbN.trans hbM)
  obtain ⟨ss1, hss1, hsr1, hsk1, hsal1, hsin1⟩ := hs1
  have hslH : GzrdSlotOK mH bid := ⟨ss1, hbidH.trans hss1, hsr1, hsk1, hsal1, hsin1⟩
  have hkH : Sem.readVal prog.tags mH bid 0 (.int .u32) = some (.int .u32 k) := by
    rw [readVal_eq_of_blocks_eq prog.tags hbidH]; exact hk1
  have hbinM : 0 ≤ boffC.toInt ∧ boffC.toInt.toNat + k.toNat ≤ bblkM.size := by
    have := hwa.1.1
    simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hinb
    omega
  have hxi : (BitVec.ofInt IntKind.i64.bits x).toInt = x := gzrd_i64_toInt hx1 hx2
  have hxk : x + k.toNat ≤ 2 ^ 63 - 1 := by
    have := hpos x (by rw [← hgz]; exact hx); omega
  have hr : IntKind.i64.inRange ((BitVec.ofInt IntKind.i64.bits x).toInt + k.toNat) = true := by
    rw [hxi]; exact gzrd_i64_inRange hx1 hxk
  dsimp only
  rw [gzrd_exitBlockR]
  rotate_left
  · rfl
  · rfl
  refine gzrd_acct_vc h hslH hkH hbbH hbinM.1 (by omega) hsH (by simp [FieldVals.set]) hr
    (fun off' m4 hoff' hs4 hmut4 => ?_)
  -- the loop head at `mR1` and the memcpy step
  have hm0 : (m0.blocks bid).isNone = true :=
    gzrd_m0_none E.2.1.1 (E.2.2.2.1.abs_clean bid (List.mem_singleton.mpr rfl))
  have HR1 := gzrd_head_slotMut hHR hm0 hmut1
  have S1 := HR1.1
  have hdA : ¬ (bb ∈ gw1.ownedList ∨ bb = os1.errnoBlk ∨ os1.strerrorBlk = some bb) := fun hc => hd (by
    rcases hc with hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hc)))
  have hgzM' : mM.blocks gw1.gzBid = mR1.blocks gw1.gzBid := by rw [hgz]; exact hgzM
  have hcong : ∀ {tP : Bool}, GzStateInvBase tP true true prog.tags gEnv mR1 gw1 →
      GzStateInvBase tP true true prog.tags gEnv mM gw1 := fun hI =>
    GzStateInvBase.congr_blocks (fun b hb => hother b (fun he => hdA (Or.inl (he ▸ hb))))
      (fun b blk hb1' _ hp' => hother b (fun he => by subst he; rw [hbb1] at hb1'; cases hb1'; rw [hbrw] at hp'; cases hp'))
      hI
  have effA : OSLocalEffect mR1 mM os1 os1 [(bb, boffC.toInt.toNat, boffC.toInt.toNat + k.toNat)] (fun _ => False)
      (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr mR1 os1 _) hmutA (by rw [hbb1]; rfl) (.head _) (Nat.le_refl _)
      (Nat.le_refl _)
  have FA := gzrd_frozenStep_of_gzBuf S1 effA (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr rfl)
    ⟨bblk, hbb1, hbrw⟩ hdA (hcong S1.2.1) (by rw [readIntField?_congr_block prog.tags hgzM']; exact S1.2.2.1)
    (S1.2.2.2.2.2.congr_block hgzM' rfl)
  have SM := gzrd_stepPre_of_post FA.1
  -- the stores to `x.have`, `x.next`, `x.pos` as one effect
  obtain ⟨gzb, hgzb, _, _, _, _⟩ := hrw1
  have hgbM : mM.blocks gw.gzBid = some gzb := hgzM.trans hgzb
  obtain ⟨gzbN, hgzbN, _, _⟩ := hmutN.2.2 gzb hgbM
  obtain ⟨gzbH, hgzbH, _, _⟩ := hmutH.2.2 gzbN hgzbN
  have effB0 : OSLocalEffect mM m4 os1 os1 (gzrdCopyMr gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem (OSLocalEffect.step_range_mem (OSLocalEffect.step_range_mem
      (OSLocalEffect.refl_mr mM os1 _) hmutN (by rw [hgbM]; rfl) (.head _) (by decide) (by decide))
      hmutH (by rw [hgzbN]; rfl) (.head _) (by decide) (by decide))
      hmut4 (by rw [hgzbH]; rfl) (.head _) (by decide) (by decide)
  have effB : OSLocalEffect mM m4 os1 os1 (gzrdCopyMr gw1.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) := by
    rw [hgz]; exact effB0
  have hxM : readIntField? prog.tags mM (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some x := by
    rw [readIntField?_congr_block prog.tags hgzM', hgz, readIntField?_congr_block prog.tags hgz1, ← hgz]; exact hx
  have hhvM : readNatField? prog.tags mM (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh := by
    rw [readNatField?_congr_block prog.tags hgzM', hgz, readNatField?_congr_block prog.tags hgz1, ← hgz]; exact hxh
  have hskM : readIntField? prog.tags mM (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0 := by
    rw [readIntField?_congr_block prog.tags hgzM']; exact HR1.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hnxM : readField? prog.tags mM (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) := by
    rw [readField?_congr_block prog.tags hgzM', hgz, readField?_congr_block prog.tags hgz1, ← hgz]; exact hnxt
  have hpos4 : readIntField? prog.tags m4 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some (x + k.toNat) := by
    rw [hgz]
    exact hs4.readIntField?_i64 rfl (by gz_schema_field_tac)
      (bv := BitVec.ofInt 64 (BitVec.ofInt 64 x + BitVec.ofNat 64 k.toNat).toInt)
      (by simp only [FieldVals.set, beq_self_eq_true, ↓reduceIte]; rfl) (gzrd_i64_addk_toInt k.isLt hx1 hxk)
  have hkle : k ≤ BitVec.ofNat 32 xh := by
    show k.toNat ≤ (BitVec.ofNat 32 xh).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxh32]; exact hkxh
  have hhv4 : readNatField? prog.tags m4 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some (xh - k.toNat) := by
    rw [hgz]; unfold readNatField?
    rw [gzrd_structAt_readField (v := Val.int .u32 (BitVec.ofNat 32 xh - k)) hs4 rfl gzrd_field_x_have
      (by simp [FieldVals.set])]
    show some ((BitVec.ofNat 32 xh - k).toNat) = some (xh - k.toNat)
    rw [BitVec.toNat_sub_of_le hkle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxh32]
  have hnx4 : readField? prog.tags m4 (.ptr gw1.gzBid 0) "gzFile_s" "next" =
      some (.ptr ob (Int64.ofNat (xOff + k.toNat))) := by
    rw [hgz]; exact gzrd_structAt_readField hs4 rfl gzrd_field_x_next (by simp [FieldVals.set])
  have hnext' : ∀ ob' xOff', readField? prog.tags mM (.ptr gw1.gzBid 0) "gzFile_s" "next" =
      some (.ptr ob' (Int64.ofNat xOff')) →
      readField? prog.tags m4 (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob' (Int64.ofNat (xOff' + k.toNat))) := by
    intro ob' xOff' he
    rw [hnxM] at he
    simp only [Option.some.injEq, Val.ptr.injEq] at he
    obtain ⟨rfl, he2⟩ := he
    rw [hnx4, gzrd_ofNat_shift he2]
  obtain ⟨B4, hmode4, hskip4⟩ := gzrd_copyWrite_base (tP := false) h SM.1 SM.2.1 SM.2.2.1 SM.2.2.2.1 effB hxM hhvM hskM
    hpos4 hhv4 hnext' hkxh hx0 hxk
  have hgz_ne_err : gw1.gzBid ≠ os1.errnoBlk := by rw [hgz]; exact hne
  have hgbM' : mM.blocks gw1.gzBid = some gzb := by rw [hgz]; exact hgbM
  have hsafe4 := gzStrmMsgSafe_of_osLocalEffect h effB hgbM' hgz_ne_err id rfl
    (fun r hr _ => by rcases gzrdCopyMr_mem hr with rfl; (dsimp only; omega)) SM.2.2.2.2.2
  have FB := frozenGzReadStepPost_of_gzOnly SM effB (fun r hr => by rcases gzrdCopyMr_mem hr with rfl; rfl) B4 hmode4
    hsafe4
  have hst4 := gzrd_stepPre_of_post FB.1
  have hxR1 : readIntField? prog.tags mR1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some x := by
    rw [← readIntField?_congr_block prog.tags hgzM']; exact hxM
  have hT4 : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m4 gw1 := fun hi => by
    rcases HR1.2.2.2.2.1 hi with ht | hpm
    · exact (gzrd_copyWrite_base (tP := true) h SM.1 (hcong ht) SM.2.2.1 SM.2.2.2.1 effB hxM hhvM hskM hpos4 hhv4
        hnext' hkxh hx0 hxk).1
    · exfalso; rw [hxR1] at hpm; cases hpm; exact gzrd_absurd_max hxk rfl hkmin hx0 hr0
  have FT := gzrd_frozenStep_mono (Y := fun b => b = bb ∨ b = bid)
    (fun b hb => by rcases hb with (h1 | h1) | h1; exact h1; exact Or.inl h1; exact h1.elim)
    (gzrd_frozenStep_trans hown2 (gzrd_frozenStep_trans hown2 HR1.2.1 FA) FB)
  have hbb4 : m4.blocks bb = some bblkM := (hmut4.2.1 bb hbgz).trans hbbH
  have hbbM4 : m4.blocks bb = mM.blocks bb := hbb4.trans hbM.symm
  have hbid4 : m4.blocks bid = mR1.blocks bid := (hmut4.2.1 bid (Ne.symm hgzbid)).trans hbidH
  have hslot4 : GzrdSlotOK m4 bid := ⟨ss1, hbid4.trans hss1, hsr1, hsk1, hsal1, hsin1⟩
  have hsum := hHR.2.2.2.2.2.1
  have hoff := hHR.2.2.2.2.2.2.2.1
  have hgot4 : (got + BitVec.setWidth 64 k).toNat = got.toNat + k.toNat :=
    gzrd_bv_add_toNat (Nat.lt_of_le_of_lt (by rw [← hsum]; exact Nat.add_le_add_left (Nat.le_trans hkr hrl) _) len.isLt)
  have hlen4 : (lenC - BitVec.setWidth 64 k).toNat = lenC.toNat - k.toNat := gzrd_bv_sub_toNat (Nat.le_trans hkr hrl)
  have hPA : PreservesOutsideRange mR1 mM bb boffC k.toNat := gzrd_preserves_of_mut hmutA hbinM.1 (Nat.le_refl _)
    (Nat.le_refl _)
  have hrd4 : (got + BitVec.setWidth 64 k).toNat = 0 ∨
      Readable m4 (.ptr bb boff) (got + BitVec.setWidth 64 k).toNat := by
    rw [hgot4]
    exact (gzrd_readable_concat hPA hoff HR1.2.2.2.2.2.2.2.2.1 (Or.inr hrdA) (by rw [hbb1]; rfl)).imp id
      (Readable.congr_block hbbM4)
  have hpres4 : PreservesOutsideRange m2 m4 bb boff len.toNat :=
    (HR1.2.2.2.2.2.2.2.2.2.1.trans (gzrd_preserves_shrink hPA (by rw [hoff]; omega) (by rw [hoff]; omega))).trans
      (PreservesOutsideRange.congr_block rfl hbbM4 (PreservesOutsideRange.refl mM bb boff _))
  have hmetaM := hwa.1
  have hwr4 : Writable m4 (.ptr bb off') (lenC - BitVec.setWidth 64 k).toNat := by
    refine ⟨bb, off', bblkM, rfl, hbb4, hmetaM.2.2.1.trans hbrw, ?_⟩
    rw [hlen4]
    have := hmetaM.1
    simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbin ⊢; omega
  have hoff4 : off'.toInt = boff.toInt + (got + BitVec.setWidth 64 k).toNat := by
    rw [hgot4, hoff', hoff]; push_cast; omega
  have hsum4 : (got + BitVec.setWidth 64 k).toNat + (lenC - BitVec.setWidth 64 k).toNat = len.toNat := by
    rw [hgot4, hlen4]; exact gzrd_sum_sub hsum (Nat.le_trans hkr hrl)
  have hk0 : k.toNat ≠ 0 := gzrd_min_ne hkmin hx0 hr0
  have hd1 := HR1.2.2.2.2.2.2.2.2.2.2.2.1
  have HXo := gzrd_read_exit (strict := strict) (contracts := contracts) h gzrd_read_ret
  dsimp only [gzrdBlk51]
  rw [gzrd_exitBlockR]
  · refine (gzrd_read_next HXo E (fun hl _ => ⟨⟨hst4, FT, HR1.2.2.1, HR1.2.2.2.1, fun hi => Or.inl (hT4 hi), hsum4,
      Nat.pos_of_ne_zero (fun h0 => hl (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))), hoff4, hrd4, hpres4, hwr4, hd1,
      hslot4, hskip4⟩, fun hs => ?_⟩) (fun _ => ⟨hst4, FT, HR1.2.2.1, HR1.2.2.2.1, hT4, hsum4, hoff4, hrd4, hpres4, hd1,
      hslot4, by rw [hbb4]; rfl, GzrdSkipHaveOK.of_skip0 hskip4⟩)).1
    rw [hn hs, gzrdReadMeas_eq, gzrdReadMeas_eq]
    obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp (hb1 hs)
    rw [hrb]
    dsimp only [Option.getD]
    rw [hlen4]
    exact gzrdReadMeasN_lt2 (gzrdReadPhase_le _ _ _) (Nat.le_refl _) (Nat.sub_le _ _) (Or.inl (gzrd_sub_lt hk0 (Nat.le_trans hkr hrl)))
  · rfl
  · rfl

end Zlib.Proof.GzreadRd
