import Zlib.Proof.Deflate.Api.Set.Dict19
import Zlib.Proof.Deflate.Api.Set.DictMono

/-!
# `deflateSetDictionary`: the inner-loop core invariant (`Zlib.Proof.DeflateApiSetDict20`)

`sdQC`: with `S = str + n` (constant through the inner loop, `= strstart + lookahead - 2` at entry) the hash-chain
state `FwHashState … S n` of `fill_window`'s insert loop and the head horizon `FwHorizon … (S + 2)`, for the
loop-head `level` / `matches` / `hash_size` / `w_size`, the state-block frame (only `ins_h` written) and
`S + 2 ≤ 2 * w_size`. `sdLQCInit_holds`: the entry (chain bound raised from `strstart` to `S` by
`dapiM_validPrevChain_up` / `dapiM_slidOnce_up`; `insert = 0` since `lookahead ≥ 3`).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option maxHeartbeats 8000000 in
/-- Loop-head facts used by the inner invariant (from the core invariant, at `strstart = ss`, `lookahead = la`). -/
theorem dapiS_head {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness} {ss la : Nat}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw)
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hla : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) :
    ∃ (lv : Int) (mt ws hs ins ml : Nat) (ma strat lf bs : Int),
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lv ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some ws ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_length" = some ml ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "strategy" = some strat ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      0 < ws ∧ ss + la ≤ 2 * ws ∧
      NonPtrBytes m dw.prevBid (2 * ws) ∧
      (∃ ih, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih ∧ ih < hs) ∧
      dw.winBid ≠ dw.stBid ∧ dw.winBid ≠ dw.prevBid ∧ dw.winBid ≠ dw.headBid ∧
      dw.pbufBid ≠ dw.stBid ∧ dw.pbufBid ≠ dw.prevBid ∧ dw.pbufBid ≠ dw.headBid ∧
      (∃ hm' wm', readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_mask" = some hm' ∧ hm' + 1 = hs ∧
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_mask" = some wm' ∧ wm' + 1 = ws) ∧
      (∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        hv.toNat < 2 * ws) ∧
      ((lv ≠ 0 ∨ mt = 0) → ValidPrevChain tags m dw.headBid dw.prevBid hs ws ss) ∧
      ((lv = 0 ∧ mt = 1) → SlidOnceValid tags m dw.headBid dw.prevBid hs ws ss ins) := by
  have hchain := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases h with ⟨hnodup, _, _, _, _, _, _, _, _, _, _, ⟨_, _, lf, lv, strat, _, _, _, hlf, hlv, _, _, hst, _, _⟩, hwinf,
    hpend, _⟩
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hsw, hsp, hsh, hspb⟩, ⟨hwp, hwh, _⟩, ⟨hph, hppb⟩, hhpb⟩ := hnd
  rcases hwinf with ⟨wb, ws, wm, wz, _, hws, hwm, _, _, _, hb3, hb4, hb5, _, _, _, _, _, hnp, hhash, hpos⟩
  rcases hhash with ⟨insH, hbits, hs, hmk, _, _, hih, _, hhs, hhm, _, _, _, hh3, hh4, _, _, hihlt, _, _, _, _, _, _, _,
    hhrd⟩
  rcases hpos with ⟨bs, ml, _, ma, ss', _, la', _, _, _, _, _, ins, _, _, _, hbs, hml, _, hma, hss', _, hla', _, _, _,
    _, _, hins, _, _, _, hle1, _⟩
  rcases hpend with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmt, _⟩
  rw [hss] at hss'; rw [hla] at hla'
  injection hss' with e1; injection hla' with e2
  subst e1 e2
  have : 1 ≤ 2 ^ wb := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ hbits := Nat.one_le_two_pow
  obtain ⟨hcA, hcB⟩ := hchain lv mt ws hs ss ins hlv hmt hws hhs hss hins
  exact ⟨lv, mt, ws, hs, ins, ml, ma, strat, lf, bs, hlv, hmt, hws, hhs, hins, hml, hma, hst, hlf, hbs,
    by omega, by omega, hnp, ⟨insH, hih, hihlt⟩, Ne.symm hsw, hwp, hwh, Ne.symm hspb, Ne.symm hppb,
    Ne.symm hhpb.1, ⟨hmk, wm, hhm, by omega, hwm, by omega⟩,
    fun i hi => let ⟨hv, r, b⟩ := hhrd i hi; ⟨hv, r, b⟩, hcA, hcB⟩

theorem dapiS_readNat_of_vals {tags : TypeEnv} {m : Mem} {b : BlockId} {vals : FieldVals} {fld : String} {n : Nat}
    (hok : StructLayoutOK tags internalStateSchema)
    (hs : StructAt tags m b 0 internalStateSchema true vals)
    (hf : internalStateSchema.field? fld = some (dcFd fld))
    (hv : vals fld = some (.int .u32 (BitVec.ofNat 32 n))) (hn : n < 2 ^ 32) :
    readNatField? tags m (.ptr b 0) "internal_state" fld = some n := by
  have hmem := StructSchema.field?_mem hf
  have hfl := hok.fieldLayoutSome _ hmem.1
  rw [hmem.2] at hfl
  unfold readNatField? readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl, hfl]
  dsimp only [bind, Option.bind]
  rw [hs.readField (fld := fld) (fd := dcFd fld) hf hv]
  simp [IntKind.signed, Nat.mod_eq_of_lt hn]

/-- The core of the inner insert-loop invariant (`S = str + n`). -/
def sdQC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Nat → Nat → Mem → Prop :=
  fun s0 str n mI =>
  ∃ (sbC : BlockId) (soffC : Int64) (dwC : DeflateWitness) (lv : Int) (mt ws hs ss0 la0 : Nat),
    s0.regs.lookup "s" = some (.ptr dwC.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) ∧
    DeflateWindowInv prog.tags gEnv s0.mem (.ptr sbC soffC) dwC ∧
    readIntField? prog.tags s0.mem (.ptr dwC.stBid 0) "internal_state" "level" = some lv ∧
    readNatField? prog.tags s0.mem (.ptr dwC.stBid 0) "internal_state" "matches" = some mt ∧
    readNatField? prog.tags s0.mem (.ptr dwC.stBid 0) "internal_state" "w_size" = some ws ∧
    readNatField? prog.tags s0.mem (.ptr dwC.stBid 0) "internal_state" "hash_size" = some hs ∧
    readNatField? prog.tags s0.mem (.ptr dwC.stBid 0) "internal_state" "strstart" = some ss0 ∧
    readNatField? prog.tags s0.mem (.ptr dwC.stBid 0) "internal_state" "lookahead" = some la0 ∧
    str + n + 2 = ss0 + la0 ∧ ss0 + la0 ≤ 2 * ws ∧
    LibGlobalsOk prog gEnv m0 os0 mI s0.os ∧
    (∃ w : List String, (∀ f ∈ w, f = "ins_h") ∧ StBytesOutside s0.mem mI dwC.stBid 0 internalStateSchema w) ∧
    mI.blocks dwC.winBid = s0.mem.blocks dwC.winBid ∧ mI.blocks dwC.pbufBid = s0.mem.blocks dwC.pbufBid ∧
    (∀ b, (s0.mem.blocks b).isSome = true → b ≠ dwC.stBid → b ≠ dwC.prevBid → b ≠ dwC.headBid →
      mI.blocks b = s0.mem.blocks b) ∧
    (∀ pblk, s0.mem.blocks dwC.prevBid = some pblk →
      ∃ pblk', mI.blocks dwC.prevBid = some pblk' ∧ BlockMetaEq pblk pblk') ∧
    (∀ hblk, s0.mem.blocks dwC.headBid = some hblk →
      ∃ hblk', mI.blocks dwC.headBid = some hblk' ∧ BlockMetaEq hblk hblk') ∧
    NonPtrBytes mI dwC.prevBid (2 * ws) ∧
    (∃ ih, readNatField? prog.tags mI (.ptr dwC.stBid 0) "internal_state" "ins_h" = some ih ∧ ih < hs) ∧
    FwHashState prog.tags mI dwC.headBid dwC.prevBid hs ws (str + n) n (lv ≠ 0 ∨ mt = 0) (lv = 0 ∧ mt = 1) ∧
    FwHorizon prog.tags mI dwC.headBid hs ws (str + n + 2) (lv ≠ 0 ∨ mt = 0) (lv = 0 ∧ mt = 1) ∧
    sdEF prog s0.os sbC soffC dwC s0.mem mI

set_option maxHeartbeats 8000000 in
theorem sdLQCInit_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : SDLQCInit prog gEnv m0 os0 (sdQC prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss hH
  obtain ⟨hp, hP, hla, hla3, hss⟩ := id hH
  obtain ⟨hlibm, hwinm, _, _, _⟩ := sdP_pin h hp hP
  obtain ⟨lv, mt, ws, hs, ins, ml, ma, strat, lf, bs, flv, fmt, fws, fhs, fins, fml, fma, fst, flf, fbs, hws0, hbd,
    hnp, hih, _, _, _, _, _, _, _, hhv, hcA, hcB⟩ := dapiS_head hwinm.1 hss hla
  have hins0 : ins = 0 := (hwinm.2.1.2.2 ml ma la lv strat lf bs ss ins fml fma hla flv fst flf fbs hss fins).2.2 hla3
  subst hins0
  have hstr := hwinm.2.2.1 lv mt hs ws ss 0 flv fmt fhs fws hss fins
  have hhz := DeflateHeadHorizon.toFw hwinm.2.2.2 flv fmt fhs fws hss hla
  refine ⟨sb, soff, dw, lv, mt, ws, hs, ss, la, by simp [sdLS1, sdRegsY], hwinm, flv, fmt, fws, fhs, hss, hla,
    by omega, hbd, hlibm,
    ⟨[], ⟨fun f hf => by simp at hf, StBytesOutside.refl m dw.stBid 0 internalStateSchema⟩⟩, rfl, rfl,
    fun _ _ _ _ _ => rfl,
    fun pblk hb => ⟨pblk, hb, BlockMetaEq.refl _⟩, fun hblk hb => ⟨hblk, hb, BlockMetaEq.refl _⟩, hnp, hih,
    ⟨fun a => dapiM_validPrevChain_up (by omega) (hcA a), fun b => dapiM_slidOnce_up (hcB b),
      fun a i hi => ?_, hhv⟩, ?_, sdEF_refl prog os sb soff dw m⟩
  · obtain ⟨hv, r, hb⟩ := hstr.1 a i hi
    exact ⟨hv, r, by omega⟩
  · rw [show ss + (la - 2) + 2 = ss + la by omega]; exact hhz

set_option maxHeartbeats 8000000 in
theorem sdLQCStep_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : SDLQCStep prog gEnv m0 os0 (sdQC prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss str n mI
    vals ih hsh hm wk hsz wblk pblk hblk H mA' hv m1' pblk1 m2' hblk2 hH _ hqc hn hpre hpost
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  obtain ⟨sbC, soffC, dwC, lv, mt, ws, hs, ss0, la0, hsreg, hwinC, flv, fmt, fws, fhs, fss0, fla0, hS, hbd, hlibI,
    ⟨wl, hwl, hbo⟩, hwinI, hpbI, hfrI, hpmI, hhmI, hnpI, _, hfw, hhz, hef⟩ := hqc
  obtain ⟨hp, hP, hla, _, hss⟩ := id hH
  have hwm := (sdP_pin h hp hP).2.1
  have htcm := (sdP_pin h hp hP).2.2.1
  have e : dwC.stBid = dw.stBid := by
    simp [sdLS1, sdRegsY] at hsreg
    exact hsreg.symm
  have := DeflateWitness.unique_of_alloc e hwinC.1.toAllocInv hwm.1.toAllocInv
  subst dwC
  have epin : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sbC soffC) :=
    hwinC.1.2.2.2.2.2.2.2.1
  rw [hwm.1.2.2.2.2.2.2.2.1] at epin
  simp only [Option.some.injEq, Val.ptr.injEq] at epin
  obtain ⟨epin1, epin2⟩ := epin
  subst sbC soffC
  obtain ⟨_, _, ws2, hs2, _, _, _, _, _, _, _, _, fws2, fhs2, _, _, _, _, _, _, _, _, _, _, hw1, hw2, hw3, hp1', hp2', hp3',
    ⟨hm', wm', rhm, ehm, rwm, ewm⟩, _⟩ := dapiS_head hwm.1 hss hla
  have ews2 : ws2 = ws := Option.some.inj (fws2.symm.trans fws)
  have ehs2 : hs2 = hs := Option.some.inj (fhs2.symm.trans fhs)
  subst ws2 hs2
  obtain ⟨hsI, _, _, hvhm, _, _, _, hvwm, hwk, _, hm32, hhm, hstr, hwb13, _, _, hpb, hpperm, hpsz, _, hhb, hhperm, hhsz,
    _, _, hsp, hsh', hph⟩ := hpre
  obtain ⟨hH1, shbA, hApv, hAhd, hrvA, hb1, hwa1, hmut1, hrd1, hoth1, hb2, hwa2, hmut2, hrd2, hoth2⟩ := id hpost
  obtain ⟨stb0, hstb0, _⟩ := hwm.1.2.1
  obtain ⟨stbI, hstbI, hstrw, _⟩ := hsI.cell
  have hF := (dapiW_stFrame hok_d hcomp hbo (fun x hx => by rw [hwl x hx]; decide) hstb0 hstbI).1
  have hrhmI := dapiS_readNat_of_vals hok_d hsI rfl hvhm hm32
  have hp15 : 2 ^ wk ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hwk
  have hrwmI := dapiS_readNat_of_vals hok_d hsI rfl hvwm (by omega)
  have ehm2 : hm = hm' := by
    have := (dapiW_nat_of_eq (hF "hash_mask" (by decide))).symm.trans hrhmI
    exact Option.some.inj (this.symm.trans rhm)
  have ewm2 : 2 ^ wk - 1 = wm' := by
    have := (dapiW_nat_of_eq (hF "w_mask" (by decide))).symm.trans hrwmI
    exact Option.some.inj (this.symm.trans rwm)
  have hpw1 : 1 ≤ 2 ^ wk := Nat.one_le_two_pow
  have ews : 2 ^ wk = ws := by omega
  subst ews
  have hm1hd : m1'.blocks dw.headBid = mA'.blocks dw.headBid := hmut1.2.1 _ (Ne.symm hph)
  have hm2pv : m2'.blocks dw.prevBid = m1'.blocks dw.prevBid := hmut2.2.1 _ hph
  have hold : Sem.readVal prog.tags mI dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) = some (.int .u16 hv) :=
    (readVal_eq_of_blocks_eq prog.tags hAhd _ _).symm.trans hrvA
  have hoth_hd : ∀ i < hs, i ≠ H.toNat →
      Sem.readVal prog.tags m2' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal prog.tags mI dw.headBid (Int64.ofNat (2 * i)) (.int .u16) := fun i hi hne => by
    rw [hoth2 i hne (by omega), readVal_eq_of_blocks_eq prog.tags hm1hd, readVal_eq_of_blocks_eq prog.tags hAhd]
  have hnew_pv : Sem.readVal prog.tags m2' dw.prevBid (Int64.ofNat (2 * (str % 2 ^ wk))) (.int .u16) =
      some (.int .u16 hv) := by
    rw [readVal_eq_of_blocks_eq prog.tags hm2pv]; exact hrd1
  have hoth_pv : ∀ j < 2 ^ wk, j ≠ str % 2 ^ wk →
      Sem.readVal prog.tags m2' dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal prog.tags mI dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) := fun j hj hne => by
    rw [readVal_eq_of_blocks_eq prog.tags hm2pv, hoth1 j hne (by omega), readVal_eq_of_blocks_eq prog.tags hApv]
  have hfw' := fwHashState_insert_step (by omega) (by omega) rfl hn (by omega) (by omega) hold hrd2 hoth_hd hnew_pv
    hoth_pv hfw
  have hhz' := FwHorizon.insert_step (by omega) (by omega) hrd2 hoth_hd hhz
  have hst2 : m2'.blocks dw.stBid = mA'.blocks dw.stBid := (hmut2.2.1 _ hsh').trans (hmut1.2.1 _ hsp)
  have hframe : ∀ b, (mI.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.prevBid → b ≠ dw.headBid →
      m2'.blocks b = mI.blocks b := fun b hb h1 h2 h3 => sdLIns_frame hpost b hb h1 h2 h3
  -- LibGlobalsOk along the step
  have hlibA : LibGlobalsOk prog gEnv m0 os0 mA' os := by
    refine dapiW_lib_step hlibI (fun b => b = dw.stBid)
      (fun b hb hs' => shbA.sh.eff_block.2.2.1 b hs' (touchesBlock_nil _) hb id) ?_
    rintro b rfl
    obtain ⟨stbA, hstbA⟩ := shbA.sh.sAt.blk_some
    exact ⟨stbI, stbA, hstbI, hstrw rfl, hstbA, (shbA.bytesOut stbI stbA hstbI hstbA).1⟩
  have hlib1 := dapiW_lib_mut hlibA hmut1 ((hApv.trans hpb)) hpperm
  have hlib2 := dapiW_lib_mut hlib1 hmut2 ((hm1hd.trans (hAhd.trans hhb))) hhperm
  -- `ins_h` after the step
  have hihA : readNatField? prog.tags mA' (.ptr dw.stBid 0) "internal_state" "ins_h" = some H.toNat :=
    dapiS_readNat_of_vals hok_d shbA.sh.sAt rfl (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact FieldVals.set_self _ _ _)
      H.isLt
  -- `prev` stays non-pointer
  have hnpA : NonPtrBytes mA' dw.prevBid (2 * 2 ^ wk) := NonPtrBytes.congr_block hApv hnpI
  obtain ⟨pbk, hpbk, _⟩ := DeflateStateInvCore'.owned_heap hwm.1 dw.pbufBid (by simp [DeflateWitness.ownedList])
  have hmodlt := Nat.mod_lt str (show 0 < 2 ^ wk by omega)
  have hnp1 := fw_nonPtr_mut (hApv.trans hpb) (by omega) hmut1 ⟨hv, hrd1⟩ hnpA
  refine ⟨sb, soff, dw, lv, mt, 2 ^ wk, hs, ss0, la0, hsreg, hwinC, flv, fmt, fws, fhs, fss0, fla0, by omega, hbd,
    hlib2, ⟨wl ++ ["ins_h"], fun f hf => ?_, (StBytesOutside.trans ⟨stbI, hstbI⟩ hbo shbA.bytesOut).of_blocks_eq hst2⟩,
    (hframe _ (by rw [hwb13]; rfl) hw1 hw2 hw3).trans hwinI,
    (hframe _ (by rw [hpbI]; show (m.blocks dw.pbufBid).isSome = true; rw [hpbk]; rfl) hp1' hp2' hp3').trans hpbI,
    fun b hb h1 h2 h3 => (hframe b (by rw [hfrI b hb h1 h2 h3]; exact hb) h1 h2 h3).trans (hfrI b hb h1 h2 h3),
    fun pblk0 h0 => by
      obtain ⟨pI, hI, hme⟩ := hpmI pblk0 h0
      rw [hpb] at hI; cases hI
      exact ⟨pblk1, hm2pv.trans hb1, hme.trans hwa1.1⟩,
    fun hblk0 h0 => by
      obtain ⟨hI', hI, hme⟩ := hhmI hblk0 h0
      rw [hhb] at hI; cases hI
      exact ⟨hblk2, hb2, hme.trans hwa2.1⟩,
    NonPtrBytes.congr_block hm2pv hnp1,
    ⟨H.toNat, by rw [readNatField?_congr_block prog.tags hst2]; exact hihA, by omega⟩,
    by rw [show str + 1 + (n - 1) = str + n by omega]; exact hfw',
    by rw [show str + 1 + (n - 1) + 2 = str + n + 2 by omega]; exact hhz', ?_⟩
  rotate_left
  · have hex := sdEF_hex hwm htcm
    have hsbm : (m.blocks sb).isSome = true := hex sb (Or.inl ⟨_, List.mem_singleton_self _, rfl⟩)
    have hsbn := hp.2.2.2.2.1
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsbn
    obtain ⟨hsst, _, hsprv, hshd, _⟩ := hsbn
    have hsbI : mI.blocks sb = m.blocks sb := hfrI sb hsbm hsst hsprv hshd
    have hown_st : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
    have hown_pv : dw.prevBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
    have hown_hd : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
    have heA := sdEF_trans hef shbA.sh.eff
      (fun b i hin hno => absurd (by
        obtain ⟨r, hr, hrb, _⟩ := hin
        simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown_st) hno)
      (fun b ht hno => absurd (by
        obtain ⟨r, hr, hrb⟩ := ht
        simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown_st) hno)
      (fun _ h => h.elim) hex
      (fun g hg => by
        simp only [sdKeep, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> exact sd_readField_unchanged shbA.sh hok_d rfl (by decide))
      (readField?_congr_block prog.tags (shbA.sh.eff_block.2.2.1 sb (by rw [hsbI]; exact hsbm)
        (touchesBlock_nil _) hsst id))
    have he1 := sdEF_trans heA (LocalEffect.of_memMutRange (os := os) hmut1 (by rw [hApv, hpb]; rfl))
      (fun b i hin hno => absurd (by
        obtain ⟨r, hr, hrb, _⟩ := hin
        simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown_pv) hno)
      (fun b ht hno => absurd (by
        obtain ⟨r, hr, hrb⟩ := ht
        simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown_pv) hno)
      (fun _ h => h.elim) hex
      (fun g _ => readField?_congr_block prog.tags (hmut1.2.1 _ hsp))
      (readField?_congr_block prog.tags (hmut1.2.1 _ hsprv))
    exact sdEF_trans he1 (LocalEffect.of_memMutRange (os := os) hmut2 (by rw [hm1hd, hAhd, hhb]; rfl))
      (fun b i hin hno => absurd (by
        obtain ⟨r, hr, hrb, _⟩ := hin
        simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown_hd) hno)
      (fun b ht hno => absurd (by
        obtain ⟨r, hr, hrb⟩ := ht
        simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown_hd) hno)
      (fun _ h => h.elim) hex
      (fun g _ => readField?_congr_block prog.tags (hmut2.2.1 _ hsh'))
      (readField?_congr_block prog.tags (hmut2.2.1 _ hshd))
  rcases List.mem_append.mp hf with h1 | h1
  · exact hwl f h1
  · simpa using h1

/-- `deflateSetDictionary_safe` with the inner invariant fixed to `sdQ (sdQC …)`: remaining are the state at the
second `fill_window` call and the tail's post. -/
theorem deflateSetDictionary_safe_of_fillTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv)
    (hfpre : SDLAFillPre prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv (sdQC prog gEnv m0 os0)))
    (hpost : SDTailPost prog gEnv m0 os0 (sdX prog gEnv m0 os0)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_core'' h hneg (sdQC prog gEnv m0 os0) (sdLQCInit_holds h) (sdLQCStep_holds h) hfpre hpost

end Zlib.Proof.DeflateApi
