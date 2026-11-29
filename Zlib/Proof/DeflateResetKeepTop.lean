import Zlib.Proof.DeflateResetKeepFinish

/-!
# `deflateResetKeepSpec` / `deflateResetSpec` packaging (`Zlib.Proof.DeflateResetKeepTop`)

The body of `deflateResetKeep` is fully verified up to two pure post-assembly obligations:
`RKReadyObl` (`DeflateLmInitReady` in the final memory) and `RKInvObl`
(`DeflateStateInv m → DeflateStateInv m'`). All other clauses of `FrozenDeflateResetKeepLivePost`
are proved here (`rkAsm_of`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Hypotheses of `RKAsm`, bundled. -/
structure RKFinal (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m mc mA mB mG : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (v1 v2 v4 : FieldVals) (w1 w2 w4 : List String)
    (w0 wv st : Int) (mv : BitVec 32) (ss : Nat) : Prop where
  pa : RKPhaseA prog gEnv m0 os0 m mc mA os sb soff dw v1 v2 w1 w2 w0 wv st mv
  htr : FrozenTrInitPost prog gEnv m0 os0 mA os [.ptr dw.stBid 0] .void mB os
  rkG : RKH prog.tags mB os mG sb soff dw.stBid v1 [] v4 w4
  hw4 : ∀ x ∈ w4, x = "matches" ∨ x = "block_start" ∨ x = "lookahead" ∨ x = "match_length" ∨
    x = "prev_length" ∨ x = "match_available"
  r_ss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss
  h_mt : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "matches" = some mv.toNat
  h_bs : readIntField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int)
  h_la : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0
  h_ml : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "match_length" = some 2
  h_pl : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "prev_length" = some 2
  h_ma : readIntField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "match_available" = some 0

/-- Remaining obligation 1: `DeflateLmInitReady` after `deflateResetKeep`. -/
def RKReadyObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc mA mB mG : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (v1 v2 v4 : FieldVals) (w1 w2 w4 : List String) (w0 wv st : Int) (mv : BitVec 32) (ss : Nat),
    RKFinal prog gEnv m0 os0 m mc mA mB mG os sb soff dw v1 v2 v4 w1 w2 w4 w0 wv st mv ss →
    DeflateLmInitReady prog.tags gEnv mG (.ptr sb soff) dw

/-- Remaining obligation 2: `DeflateStateInv` is preserved by `deflateResetKeep`. -/
def RKInvObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc mA mB mG : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (v1 v2 v4 : FieldVals) (w1 w2 w4 : List String) (w0 wv st : Int) (mv : BitVec 32) (ss : Nat),
    RKFinal prog gEnv m0 os0 m mc mA mB mG os sb soff dw v1 v2 v4 w1 w2 w4 w0 wv st mv ss →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → DeflateStateInv prog.tags gEnv mG (.ptr sb soff) dw

theorem RKH.readField1 {tags : TypeEnv} {mI m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {stBid : BlockId} {v1 v2 : FieldVals} {w1 w2 : List String} {fld : String}
    (sh : RKH tags mI os m sb soff stBid v1 w1 v2 w2)
    (hcomp : StructSchemaComplete tags zStreamSchema) (hnw : fld ∉ w1) :
    readField? tags m (.ptr sb soff) "z_stream_s" fld = readField? tags mI (.ptr sb soff) "z_stream_s" fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "z_stream_s") fld with
  | none => rfl
  | some p =>
    rcases p with ⟨foff, fty⟩
    simp only [bind, Option.bind]
    rw [sh.sh.readVal_unchanged1 hcomp hfl hnw]

theorem le_drop2_dr {m m' : Mem} {os os' : OSState} {r1 r2 : BlockId × Nat × Nat} {S : BlockId → Prop}
    {a f : BlockId → Prop} (hS : S r2.1)
    (h : LocalEffect m m' os os' [r1, r2] (fun _ => False) a f) :
    LocalEffect m m' os os' [r1] S a f := by
  rcases h with ⟨hn, hos, hp, hm, hfr, hal⟩
  refine ⟨hn, hos, ?_, ?_, hfr, hal⟩
  · intro x hs hnt hnS hnf
    refine hp x hs ?_ id hnf
    rintro ⟨r, hr, hrb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hnt ⟨_, .head _, hrb⟩
    · exact hnS (hrb ▸ hS)
  · intro x blk hb _ hnf
    by_cases hx : TouchesBlock [r1, r2] x
    · obtain ⟨blk', hb', hmeta, hby⟩ := hm x blk hb (Or.inl hx) hnf
      refine ⟨blk', hb', hmeta, fun hnS i hni => hby id i ?_⟩
      rintro ⟨r, hr, hrb, hlo, hhi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hni ⟨_, .head _, hrb, hlo, hhi⟩
      · exact hnS (hrb ▸ hS)
    · have := hp x (by simp [hb]) hx id hnf
      exact ⟨blk, this.trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩

theorem readIntField?_zero_of_nat0 {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {f : Int}
    (hn : readNatField? tags m p st fld = some 0) (hi : readIntField? tags m p st fld = some f) : f = 0 := by
  unfold readNatField? at hn; unfold readIntField? at hi
  revert hn hi
  cases readField? tags m p st fld with
  | none => intro _ hi; cases hi
  | some x =>
    simp only [bind, Option.bind]
    split
    · next k bv =>
      intro hn hi
      simp only [Option.some.injEq] at hi; subst hi
      split at hn
      · simp only [Option.some.injEq] at hn
        have : bv = 0 := BitVec.eq_of_toNat_eq (by simpa using hn)
        subst this; simp
      · split at hn
        · simp only [Option.some.injEq] at hn; omega
        · cases hn
    · intro hn; cases hn

theorem rkAsm_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hr : RKReadyObl prog gEnv m0 os0) (hi : RKInvObl prog gEnv m0 os0) : RKAsm prog gEnv m0 os0 := by
  intro m mc mA mB mG os sb soff dw v1 v2 v4 w1 w2 w4 w0 wv st mv ss pa htr rkG hw4 r_ss h_mt h_bs h_la h_ml
    h_pl h_ma
  have F : RKFinal prog gEnv m0 os0 m mc mA mB mG os sb soff dw v1 v2 v4 w1 w2 w4 w0 wv st mv ss :=
    ⟨pa, htr, rkG, hw4, r_ss, h_mt, h_bs, h_la, h_ml, h_pl, h_ma⟩
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hcomp_d := internalStateSchemaComplete_of_init h
  have hsb' : sb ≠ dw.stBid := fun e => pa.sbn (e ▸ by simp [DeflateWitness.ownedList])
  have hheap := DeflateAllocInv.owned_heap pa.alloc
  have hst_own : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  -- `_tr_init` postcondition
  have htr' := htr
  obtain ⟨⟨_, _, _, sPtrT, stT, hargsT, hspT, hfpT, _, _, hunchT, _, _, _, _, _, hbvT, _, hsnT, _⟩,
    sPtrL, stL, hargsL, hspL, heffT⟩ := htr'
  have hsT : sPtrT = .ptr dw.stBid 0 := by injection hargsT with e; exact e.symm
  subst hsT
  have hstT : stT = dw.stBid := by injection hspT with e; exact e.symm
  subst hstT
  have hsL : sPtrL = .ptr dw.stBid 0 := by injection hargsL with e; exact e.symm
  subst hsL
  have hstL : stL = dw.stBid := by injection hspL with e; exact e.symm
  subst hstL
  have hsbB : mB.blocks sb = mA.blocks sb := by
    obtain ⟨b0, hb0⟩ := pa.rk.sh.s1.blk_some
    exact hfpT.1 sb (by simp [hb0]) hsb'
  -- field chains
  have hSA : ∀ fld, readField? prog.tags mG (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun fld =>
    (rkG.readField1 hcomp_s (List.not_mem_nil)).trans (readField?_congr_block prog.tags hsbB)
  have hS : ∀ fld, fld ∉ w1 → readField? prog.tags mG (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld hnw =>
    (hSA fld).trans ((pa.rk.readField1 hcomp_s hnw).trans (readField?_congr_block prog.tags (pa.mu.2 sb)))
  have hnatA : ∀ fld, readNatField? prog.tags mG (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun fld => by
    unfold readNatField?; rw [hSA]
  -- local effect `m → mG`
  have e0 : LocalEffect m mc os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (LocalEffect.refl m os).post_ext pa.mu.1 (fun b => pa.mu.2 b)
  have e1 := le_drop2_dr (S := fun b => b ∈ dw.ownedList) hst_own pa.rk.sh.eff
  have e3 := le_drop2_dr (S := fun b => b ∈ dw.ownedList) hst_own rkG.sh.eff
  have e2 : LocalEffect mA mB os os [] (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) :=
    heffT.mono (fun _ _ h => h) (fun _ h => h) (fun b hb => by have hb' : b = dw.stBid := hb; rw [hb']; exact hst_own)
      (fun _ h => h)
  have eA := LocalEffect.trans_noAlloc e0 e1 (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ _ h => h)
    (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h.elim) (fun _ h => h)
  have eB := LocalEffect.trans_noAlloc eA e2 (fun _ _ h => h) (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
    (fun _ h => h) (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)
  have eC := LocalEffect.trans_noAlloc eB e3 (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
  have heffAll : LocalEffect m mG os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) := eC
  have htouch : ∀ b, TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b → b = sb := by
    rintro b ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hrb.symm
  have hlibG : LibGlobalsOk prog gEnv m0 os0 mG os := by
    refine LocalEffect.to_libGlobalsOk pa.lib heffAll (fun x hm0x hne => ⟨fun ht => ?_, fun hown => ?_, id⟩)
    · obtain ⟨blk0, hblk0⟩ := Option.isSome_iff_exists.mp hm0x
      have hro0 := pa.lib.2.1.1 x blk0 hblk0 hne
      have hm_x := (pa.lib.2.2.roGlobals x hm0x hne).trans hblk0
      have := htouch x ht; subst this
      rcases pa.tc with ⟨_, _, sblk, hp, hsblk, hperm, _⟩; cases hp
      rw [hsblk] at hm_x; cases hm_x; rw [hperm] at hro0; cases hro0.1
    · obtain ⟨blk0, hblk0⟩ := Option.isSome_iff_exists.mp hm0x
      have hro0 := pa.lib.2.1.1 x blk0 hblk0 hne
      have hm_x := (pa.lib.2.2.roGlobals x hm0x hne).trans hblk0
      obtain ⟨b1, hb1, _, hp1⟩ := hheap x hown
      rw [hb1] at hm_x; cases hm_x; rw [hp1] at hro0; cases hro0.1
  have hw0' : ∀ w', readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some w' → w' = w0 :=
    fun w' hw' => Option.some.inj (hw'.symm.trans
      ((readIntField?_congr_block prog.tags (pa.mu.2 dw.stBid)).symm.trans pa.rw0))
  obtain ⟨wA, rA, hloA, hhiA⟩ := pa.alloc.2.2.2.1
  have hwA := hw0' wA rA
  subst hwA
  have hwvlo : -2 ≤ wv := by rw [pa.hwv]; split <;> omega
  have hwvhi : wv ≤ 2 := by rw [pa.hwv]; split <;> omega
  refine ⟨⟨rfl, rfl, hlibG, .ptr sb soff, sb, soff, dw, rfl, rfl, pa.alloc, hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F,
    hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    sb, soff, dw, rfl, pa.alloc, heffAll⟩
  rotate_right
  · -- at-rest slack: `sym_next = 0`, `bi_valid = 0`, `block_start = strstart` after `deflateResetKeep`
    have hLR := hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F
    have hnwlf : "last_flush" ∉ w4 := fun hm => by
      rcases hw4 _ hm with e | e | e | e | e | e <;> exact absurd e (by decide)
    refine ⟨?_, ?_⟩
    rotate_left
    · unfold readIntField?
      rw [rkG.readField2 hcomp_d hnwlf, hunchT "last_flush" (by decide)]
      have := pa.rk.sh.s2.readIntField?_i32 (fld := "last_flush") rfl (by deflate_schema_field_tac) pa.vlf
        (by decide : (BitVec.ofInt 32 (-2)).toInt = -2)
      unfold readIntField? at this; exact this
    obtain ⟨_, _, _, _, _, _, _, ⟨lb, _, se, _, _, _, _, _, _, r5, _, k1, k2, _, k4, _⟩, _⟩ := hLR.1
    have tB : ∀ fld, fld ∉ w4 → readField? prog.tags mG (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld := fun fld hnw =>
      rkG.readField2 hcomp_d hnw
    have nw : ∀ fld, fld ∈ (["sym_next", "bi_valid", "strstart"] : List String) → fld ∉ w4 :=
      fun fld hf hm => by
        rcases hw4 _ hm with e | e | e | e | e | e <;> subst e <;> simp at hf
    have hsnG : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
      unfold readNatField?; rw [tB _ (nw _ (by simp))]; unfold readNatField? at hsnT; exact hsnT
    have hbvG : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "bi_valid" = some 0 := by
      unfold readNatField?; rw [tB _ (nw _ (by simp))]; unfold readNatField? at hbvT; exact hbvT
    have hnw2 : "strstart" ∉ w2 := fun hm => by
      rcases pa.hw2 _ hm with e | e | e | e | e | e <;> exact absurd e (by decide)
    have hssG : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
      unfold readNatField?
      rw [tB _ (nw _ (by simp)), hunchT "strstart" (by decide), pa.rk.readField2 hcomp_d hnw2,
        readField?_congr_block prog.tags (pa.mu.2 dw.stBid)]
      unfold readNatField? at r_ss; exact r_ss
    intro a b c d e f g1 g2 g3 g4 g5 g6
    obtain rfl := Option.some.inj (g1.symm.trans hsnG)
    obtain rfl := Option.some.inj (g2.symm.trans r5)
    obtain rfl := Option.some.inj (g3.symm.trans hssG)
    obtain rfl := Option.some.inj (g4.symm.trans h_bs)
    have hf0 := readIntField?_zero_of_nat0 hbvG g6
    refine ⟨by omega, by omega, fun _ => rfl, by omega⟩
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ?_, ⟨2, ?_⟩⟩
    · rw [hnatA]; exact pa.rk.sh.s1.readNatField?_u64 (fld := "total_in") rfl (by deflate_schema_field_tac)
        pa.vals1.ti rfl
    · rw [hnatA]; exact pa.rk.sh.s1.readNatField?_u64 (fld := "total_out") rfl (by deflate_schema_field_tac)
        pa.vals1.to rfl
    · obtain ⟨ad, had⟩ := pa.vad
      refine ⟨ad.toNat, ?_⟩
      rw [hnatA]
      exact pa.rk.sh.s1.readNatField?_u64 (fld := "adler") rfl (by deflate_schema_field_tac) had rfl
    · unfold readIntField?; rw [hSA]
      exact pa.rk.sh.s1.readIntField?_i32 (fld := "data_type") rfl (by deflate_schema_field_tac) pa.vals1.dt rfl
  · rw [hnatA]; exact pa.rk.sh.s1.readNatField?_u64 (fld := "total_in") rfl (by deflate_schema_field_tac)
      pa.vals1.ti rfl
  · rw [hnatA]; exact pa.rk.sh.s1.readNatField?_u64 (fld := "total_out") rfl (by deflate_schema_field_tac)
      pa.vals1.to rfl
  · have hnw4 : "gzhead" ∉ w4 := fun hm => by
      rcases hw4 _ hm with e | e | e | e | e | e <;> exact absurd e (by decide)
    exact (rkG.readField2 hcomp_d hnw4).trans ((hunchT "gzhead" (by decide)).trans
      (pa.rk.sh.s2.readField?_eq (fld := "gzhead") rfl (by deflate_schema_field_tac) pa.vgz))
  · intro w' hw'
    have := hw0' w' hw'; subst this
    have hnw4 : "wrap" ∉ w4 := fun hm => by
      rcases hw4 _ hm with e | e | e | e | e | e <;> exact absurd e (by decide)
    unfold readIntField?
    rw [rkG.readField2 hcomp_d hnw4, hunchT "wrap" (by decide)]
    have := pa.rk.sh.s2.readIntField?_i32 (fld := "wrap") rfl (by deflate_schema_field_tac) pa.vwrap
      (toInt_small_dr wv hwvlo hwvhi)
    unfold readIntField? at this; rw [this, pa.hwv]
  · intro fld hm
    refine hS fld (fun hw => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases pa.hw1 fld hw with e | e | e | e | e <;> rcases hm with h' | h' | h' | h' <;>
      (rw [e] at h'; exact absurd h' (by decide))
  · rw [hSA]; exact pa.rk.sh.s1.readField?_eq (fld := "msg") rfl (by deflate_schema_field_tac) pa.vals1.msg
  · exact (PreservesOutsideRange.of_blocks_eq (pa.mu.2 sb)).trans
      (pa.rk.p1.trans ((PreservesOutsideRange.of_blocks_eq hsbB).trans rkG.p1))
  · refine LocalEffect.to_framePreserved heffAll (fun b _ hna => ⟨fun ht => hna (Or.inl (htouch b ht)),
      fun hm => hna (Or.inr hm), id⟩) (fun _ _ _ => id)
  · refine ⟨heffAll.1, fun b blk hb hk => ?_⟩
    by_cases hT : TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ b ∈ dw.ownedList
    · obtain ⟨blk', hb', hmeta, _⟩ := heffAll.2.2.2.1 b blk hb hT id
      refine ⟨fun hn => ?_, blk', hb', hmeta.2.2.2.1.trans hk⟩
      exfalso
      rcases hT with ht | hown
      · exact hn (by rw [htouch b ht]; rfl)
      · obtain ⟨b0, hb0, hk0, _⟩ := hheap b hown
        rw [hb0] at hb; cases hb; rw [hk] at hk0; cases hk0
    · have := heffAll.2.2.1 b (by simp [hb]) (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h)) id
      exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  · exact LocalEffect.to_noHeapLeak heffAll (fun _ h => h.elim)

/-- `deflateResetKeepSpec` from the two remaining post-assembly obligations. -/
noncomputable def deflateResetKeepSpecOfObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hr : RKReadyObl prog gEnv m0 os0) (hi : RKInvObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0) :=
  deflateResetKeepSpecOfSeg h userExt
    (rkSeg2_of_seg3 h userExt (rkSeg3_of_seg4 h userExt
      (rkSeg4_of h userExt (rkSeg5_holds h userExt) (rkSeg6_of h userExt (rkAsm_of h hr hi)))))

/-- `deflateResetSpec` from the two remaining `deflateResetKeep` post-assembly obligations. -/
noncomputable def deflateResetSpecOfObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hr : RKReadyObl prog gEnv m0 os0) (hi : RKInvObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateReset
      (DeflateResetLivePre prog gEnv m0 os0) (FrozenDeflateResetLivePost prog gEnv m0 os0) :=
  deflateResetSpecOf h userExt (deflateResetKeepSpecOfObl h userExt hr hi)

end Zlib.Proof
