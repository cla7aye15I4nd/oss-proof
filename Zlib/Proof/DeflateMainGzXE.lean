import Zlib.Proof.DeflateMainGzDone
import Zlib.Proof.DeflateMainTrlXE
import Zlib.Proof.DeflateMainTrlLocal2

/-!
# `deflate()` gzip header states — `DeflateXExtra` at the `pending != 0` returns (`Zlib.Proof.DeflateMainGzXE`)

Every header-state return is `flush_pending(strm); if (s->pending != 0) { s->last_flush = -1; return Z_OK; }`.
`flush_pending` leaves `pending' ≠ 0` only with `avail_out' = 0`, so clause 28 is vacuous; `status` is a header
state or `BUSY_STATE` (clause 29); `sym_next = 0` (clause 30).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The header-state return from primitive facts at the `flush_pending` entry memory `mA`. -/
theorem dmgXE_retP {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m3 mA mB mC : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {nO : Val} {aO : Nat}
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw) (hslA : DeflateRestSlack prog.tags mA dw)
    (hbvA : ∀ b, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8)
    (s_no : readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO)
    (s_ao : readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO)
    (hsbst : sb ≠ dw.stBid) (Fne : dw.stBid ≠ os.errnoBlk)
    {k : Int} (hst : readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "status" = some k) (hk : k ≠ 666)
    (hsym : readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 mA os [.ptr sb soff] .void mB os)
    {p : Nat} (hp : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p) (hp0 : p ≠ 0)
    (hmC : MemMutRange mB mC dw.stBid 76 80) :
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC := by
  obtain ⟨_, hinvB, _, hTB, pend, pend', aO', _, L, _, hpdB, s_aoB, hA', hP', hLc, _⟩ :=
    dmg_fp_facts hinvA hslA hbvA s_no s_ao hfp
  have ep : p = pend' := by rw [hpdB] at hp; exact (Option.some.inj hp).symm
  subst ep
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hSC : mC.blocks sb = mB.blocks sb := hmC.2.1 sb hsbst
  have haoC : readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "avail_out" = some 0 := by
    rw [readNatField?_congr_block _ hSC, s_aoB]; congr 1; omega
  obtain ⟨stB, hstB, _⟩ := hinvB.owned_heap _ hstO
  have hTl := dm_lf_rf h hmC hstB Fne
  refine dmtXE_of hinv3 (fun aO2 h1 h2 => absurd (by rw [haoC] at h1; injection h1 with e; exact e.symm) h2)
    (fun _ => ?_) (fun sn h1 h2 => ?_)
  · unfold readIntField?
    rw [hTl _ (by decide), hTB _ (by decide)]
    unfold readIntField? at hst; rw [hst]; intro e; injection e with e; exact hk e
  · unfold readNatField? at h1 hsym
    rw [hTl _ (by decide), hTB _ (by decide), hsym] at h1
    injection h1 with e; omega

/-- The generic header-state return: `DMMid` at the `flush_pending` entry memory `mA`. -/
theorem dmgXE_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {mA mB mC : Mem} (hmid : DMMid prog gEnv m0 os0 m3 mA os sb soff flush dw lf)
    {k : Int} (hst : readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "status" = some k) (hk : k ≠ 666)
    (hsym : readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 mA os [.ptr sb soff] .void mB os)
    {p : Nat} (hp : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p) (hp0 : p ≠ 0)
    (hmC : MemMutRange mB mC dw.stBid 76 80) :
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC := by
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, _, _, hao, _, hmut, _, hdw, hinv, hinv3⟩ := hc
  subst hdw
  obtain ⟨_, _, _, _, _, _, _, Fsbo, _, Fne⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  obtain ⟨_, _, _, _, s_nom, s_aom, _, _, _, hslm, _⟩ := dmt_mid_reads hmid
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hmid.2.2.2.1 hmid.2.2.1
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  exact dmgXE_retP h hinv3 hmid.2.2.1 hslm
    (fun b hb' => by rw [hbvm] at hb'; injection hb' with e; omega) s_nom s_aom
    (fun e => Fsbo (e ▸ hstO)) Fne hst hk hsym hfp hp hp0 hmC

theorem dmg_k_ne (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : dmgK i ≠ 666 := by
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide

/-- NAME / COMMENT (`DMGzFlushPure`'s return). -/
theorem dmgXE_flushPure {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (i : Nat) (hi1 : 2 ≤ i) (hi3 : i ≤ 3)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {bg : Nat} {m6 mB mC : Mem} (hq : DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i m6 bg)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m6 os [.ptr sb soff] .void mB os)
    {p : Nat} (hp : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p) (hp0 : p ≠ 0)
    (hmC : MemMutRange mB mC dw.stBid 76 80) :
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC :=
  dmgXE_ret h hc hq.1.1 hq.1.2.1 (dmg_k_ne i (by omega) hi3) hq.1.2.2.2.2.1 hfp hp hp0 hmC

/-- EXTRA (`DMGzXFlushPure`'s return). -/
theorem dmgXE_xflushPure {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {bg lv : Nat} {m6 mB mC : Mem} (hq : DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf m6 bg lv)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m6 os [.ptr sb soff] .void mB os)
    {p : Nat} (hp : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p) (hp0 : p ≠ 0)
    (hmC : MemMutRange mB mC dw.stBid 76 80) :
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC :=
  dmgXE_ret h hc hq.1.1 hq.1.2.1 (dmg_k_ne 1 (Nat.le_refl _) (by decide)) hq.1.2.2.2.2.1 hfp hp hp0 hmC

/-- GZIP block, `gzhead == Z_NULL` (`DMGzNullFinI`'s return). -/
def DMGzNullFinIXE (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    readField? prog.tags m2 (.ptr st 0) "internal_state" "gzhead" = some .null →
    ∀ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 →
    ∀ m5, MemMutRange m4 m5 dw.stBid 8 12 →
    readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 113)) →
    ∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 m5 os [.ptr sb soff] .void mB os →
    ∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
    ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
    readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC

theorem dmGzNullFinIXE_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzNullFinIXE prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb hgz2 m4 hb4 m5 hmut5 hrd5
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, hgzeq⟩ := dmt_mid_reads hmid
  have hA3 : ∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 :=
    fun aO h1 h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [h1, h0])
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, hsthd, _⟩, _⟩ := hnd
  have hpbst : dw.headBid ≠ dw.pbufBid := by
    intro e; have hn := hinvm.1.1; simp [DeflateWitness.ownedList, e] at hn
  have hs0 : 0 ≤ soff.toInt := by
    rcases Ftc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h Ftc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  obtain ⟨hsbne, hm0sb⟩ : sb ≠ os.errnoBlk ∧ (m0.blocks sb).isNone = true := by
    obtain ⟨hlib0, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  have hwrA : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mm nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO aO h1 h2 h3
    obtain ⟨hd', hw⟩ := Fout nO aO h1 h2
    exact ⟨hw.resolve_left h3, hd'⟩
  -- the adler step mm → m1
  obtain ⟨⟨m7, hro, hmut1⟩, hadl1, hinv1, hlib1⟩ := ha
  have hltm : ∀ b, (mm.blocks b).isSome = true → b < mm.nextBlock := fun b hb' => by
    cases hm : mm.blocks b with
    | none => simp [hm] at hb'
    | some _ => exact lt_nextBlock_of_some hm
  have h71 : ∀ b, (mm.blocks b).isSome = true → m7.blocks b = mm.blocks b := fun b hb' => hro.2.1 b (hltm b hb')
  have h1m : ∀ b, b ≠ sb → (mm.blocks b).isSome = true → m1.blocks b = mm.blocks b :=
    fun b hb' hs' => (hmut1.2.1 b hb').trans (h71 b hs')
  have hsb7 : m7.blocks sb = some sblk := (h71 sb (by simp [hsblk])).trans hsblk
  have hZ1 : ∀ fld, fld ≠ "adler" → readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mm (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => (dmg_zs_rf h hmut1 hsb7 hsbne hs0 hs1 fld hf).trans (readField?_congr_block _ (h71 sb (by simp [hsblk])))
  have hZ1N : ∀ fld, fld ≠ "adler" → readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => by unfold readNatField?; rw [hZ1 fld hf]
  have hst01 := dmg_step_adl h hinvm Fsbo hsblk hsbp hsbne hs0 hs1 hro hmut1 hlib1 hinv1 hadl1 hslm s_nom s_aom
  obtain ⟨stb, hstb, _⟩ := hinvm.owned_heap _ hstO
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid := h1m _ (Ne.symm hsbst) (by simp [hstb])
  have hsl1 : DeflateRestSlack prog.tags m1 dw := DeflateRestSlack.congr_block hS1 hslm
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hmut1.2.2 _ hsb7
  have s_no1 := (hZ1 "next_out" (by decide)).trans s_nom
  have s_ao1 := (hZ1N "avail_out" (by decide)).trans s_aom
  have htc1 : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s") :=
    typedCell_of_meta_dr (fun blk hb' => by
      rw [hsblk] at hb'; cases hb'
      exact ⟨sblk1, hsb1, hmeta1.1, hmeta1.2.1, hmeta1.2.2.1, hmeta1.2.2.2.1, hmeta1.2.2.2.2⟩) Ftc
  have hout1 : ∀ nO aO, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) ∧ (aO = 0 ∨ Writable m1 nO aO) := by
    intro nO aO h1' h2'
    rw [hZ1 _ (by decide)] at h1'; rw [hZ1N _ (by decide)] at h2'
    obtain ⟨hd', hw⟩ := Fout nO aO h1' h2'
    refine ⟨hd', hw.imp id (fun hw' => writable_congr_dr (fun b hb' => ?_) hw')⟩
    rcases hw' with ⟨b', o, blk, hp, hb'', _, _⟩; subst hp
    simp only [PtrBlock, Option.some.injEq] at hb'; subst hb'
    exact h1m _ (fun e => hd' _ rfl (Or.inr e)) (by simp [hb''])
  have hobrw1 : ∀ nO aO ob, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, m1.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob h1' h2' h3 h4
    rcases (hout1 nO aO h1' h2').2 with h0 | ⟨b, o, blk, hp, hb', hp', _⟩
    · exact absurd h0 h3
    · subst hp; simp only [PtrBlock, Option.some.injEq] at h4; subst h4; exact ⟨blk, hb', hp'⟩
  -- the local steps m1 → m5
  have hl12 := dmt_local_bytes hsl1 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.2.1
  have hl24 := dmt_local_bytes hl12.2.2.1 hb4.1 hb4.2.1 hb4.2.2.2.1 hb4.2.2.2.2.1 hb4.2.2.2.2.2.2.1
  have hinv4 := hb4.2.1
  obtain ⟨st4, hst4, _⟩ := hinv4.owned_heap _ hstO
  have hrdI : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
    unfold readIntField?; rw [hrd5]; rfl
  have hold4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666 := by
    have e4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "status" =
        readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" := by
      unfold readIntField?; rw [hb4.2.2.2.1 _ (by decide), hb.2.2.2.1 _ (by decide), readField?_congr_block _ hS1]
    rw [e4, (hs : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 57)]; simp
  have hinv5 := dm_inv_after_status h hinv4 Fsbo Fne hmut5 hrdI hold4
  have hTs := dm_st_rf h hmut5 hst4 Fne
  have hl45 := dmt_local_mut_st hb4.1 hinv4 hl24.2.2.1 Ffresh hmut5 hinv5 hTs hrdI (fun h => absurd h (by decide)) ⟨by decide, by decide⟩ (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  have hl15 := dmt_local_trans (dmt_local_trans hl12 hl24) hl45
  -- state fields m5 vs mm (other than pending / status)
  have hT5 : ∀ fld, fld ≠ "pending" → fld ≠ "status" →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := fun fld h1' h2' =>
    (hTs fld h2').trans ((hb4.2.2.2.1 fld h1').trans ((hb.2.2.2.1 fld h1').trans (readField?_congr_block _ hS1)))
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv5 : ∀ b, readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb'; unfold readNatField? at hb' hbvm; rw [hT5 _ (by decide) (by decide)] at hb'; rw [hb'] at hbvm
    injection hbvm with e; omega
  intro mB hfp p hp hp0 mC hmC _
  have hS5 : m5.blocks sb = m1.blocks sb := dmt_local_blk hl15 (by simp [hsb1]) hsbst hsbpb
  have s_no5 : readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "next_out" = some nOm := by
    rw [readField?_congr_block _ hS5]; exact s_no1
  have s_ao5 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_out" = some aOm := by
    rw [readNatField?_congr_block _ hS5]; exact s_ao1
  have hsym5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField?; rw [hT5 "sym_next" (by decide) (by decide)]; exact (hi.2.2.2.2.2.1 _ hs (by decide))
  exact dmgXE_retP h hinv3 hinv5 hl15.2.2.1 hbv5 s_no5 s_ao5 hsbst Fne hrdI (by decide) hsym5 hfp hp hp0 hmC

/-- HCRC_STATE: the HCRC block's tail (`DMGzHcrcFin`'s return). -/
def DMGzHcrcFinXE (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm', DMGzIfOut prog gEnv m0 os0 m3 mm' os sb soff flush dw lf 4 →
    ∀ m', MemMutRange mm' m' dw.stBid 8 12 →
    readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 113)) →
    ∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 m' os [.ptr sb soff] .void mB os →
    ∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
    ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
    readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC

theorem dmGzHcrcFinXE_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzHcrcFinXE prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf dw hc mm' ho m' hmut' hrd' mB hfp p hp hp0 mC hmC _
  have hc0 := hc
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, _, _, hao, _, hmut, _, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := ho.1
  obtain ⟨_, _, _, _, _, _, _, Fsbo, Ffresh, Fne⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm' os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, _, _, s_nom, s_aom, _, _, _, hslm, _⟩ := dmt_mid_reads hmid
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  obtain ⟨stblk, hstb, _⟩ := hinvm.owned_heap _ hstO
  have hrdI : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
    unfold readIntField?; rw [hrd']; rfl
  have hinv' := dm_inv_after_status h hinvm Fsbo Fne hmut' hrdI (by rw [ho.2.1]; simp)
  have hTs := dm_st_rf h hmut' hstb Fne
  have hl1 := dmt_local_mut_st hlibm hinvm hslm Ffresh hmut' hinv' hTs hrdI (fun h => absurd h (by decide)) ⟨by decide, by decide⟩ (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hmid.2.2.2.1 hinvm
  have hbv' : ∀ b, readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb; unfold readNatField? at hb hbvm; rw [hTs _ (by decide)] at hb; rw [hb] at hbvm
    injection hbvm with e; omega
  have hS' : m'.blocks sb = mm'.blocks sb := hmut'.2.1 sb hsbst
  have hsym' : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField?; rw [hTs "sym_next" (by decide)]; exact ho.2.2.2.2.1
  exact dmgXE_retP h hinv3 hinv' hl1.2.2.1 hbv' (by rw [readField?_congr_block _ hS']; exact s_nom)
    (by rw [readNatField?_congr_block _ hS']; exact s_aom) hsbst Fne hrdI (by decide) hsym' hfp hp hp0 hmC

/-- HCRC_STATE: the room test's return inside `dmgHThen` (memory `mm`, status `HCRC_STATE`). -/
theorem dmgXE_hthen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {mm mB mC : Mem} (hi : DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf)
    (hs : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 103)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 mm os [.ptr sb soff] .void mB os)
    {p : Nat} (hp : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p) (hp0 : p ≠ 0)
    (hmC : MemMutRange mB mC dw.stBid 76 80) :
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC :=
  dmgXE_ret h hc hi.1 hs (by decide) (hi.2.2.2.2.2.1 _ hs (by decide)) hfp hp hp0 hmC

end Zlib.Proof.DeflateMainGz
