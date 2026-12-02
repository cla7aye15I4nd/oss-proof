import Zlib.Proof.Deflate.Stored.Body.B3
import Zlib.Proof.Deflate.Fill.WindowReadMid
import Zlib.Proof.Deflate.Stored.IterA

/-!
# `deflate_stored` segment 2b-iv: the facts available after `flush_pending` (`Zlib.Proof.DeflateStoredBodyB4`)

`ds_postflush` collapses the chain `DsMidA → _tr_stored_block → 4 writes → flush_pending` into the concrete
facts statement 17 needs: registers, invariant, `next_out` / `avail_out` after the header was flushed
(`avail_out = have`), and the window / `strstart` / `block_start` reads.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Concrete facts after statement 16. -/
def DsPostFlush (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s4 : SymState) : Prop :=
  ∃ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (lft len hv : BitVec IntKind.u32.bits)
    (ss : Nat) (bks : Int) (nO : Val) (aO : Nat),
    s4.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) ∧
    s4.regs.lookup "left" = some (.int .u32 lft, .int .u32) ∧
    s4.regs.lookup "len" = some (.int .u32 len, .int .u32) ∧
    s4.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    (lft.toNat : Int) = (ss : Int) - bks ∧ len.toNat ≤ hv.toNat ∧ aO = hv.toNat ∧
    readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    DeflateStateInv prog.tags gEnv s4.mem (.ptr sb soff) dw ∧ LibGlobalsOk prog gEnv m0 os0 s4.mem s4.os ∧
    sb ∉ dw.ownedList ∧
    readNatField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
    readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "block_start" = some bks ∧
    readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
    readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
    Writable s4.mem nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
    0 ≤ bks ∧ TypedCell prog.tags s4.mem (.ptr sb soff) (.structTy "z_stream_s") ∧
    StreamAccumulatorsInit prog.tags s4.mem (.ptr sb soff) ∧
    readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) ∧
    (∃ wblk : Block, s4.mem.blocks dw.winBid = some wblk ∧ ss ≤ wblk.size ∧
      ∀ j < ss, ∃ u : UInt8, wblk.bytes j = .byte u) ∧
    readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 ∧
    (∃ lf, readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2)

/-- Input-side facts after `flush_pending` (stated for any witness pinned by the registers). -/
def DsPostFlushIn (prog : Prog) (gEnv : Env) (s4 : SymState) : Prop :=
  ∀ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (lft len : BitVec IntKind.u32.bits),
    s4.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) →
    readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    DeflateStateInv prog.tags gEnv s4.mem (.ptr sb soff) dw →
    s4.regs.lookup "left" = some (.int .u32 lft, .int .u32) →
    s4.regs.lookup "len" = some (.int .u32 len, .int .u32) →
    ∃ nIn aIn, readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "next_in" = some nIn ∧
      readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
      len.toNat ≤ lft.toNat + aIn ∧
      (aIn = 0 ∨ Readable s4.mem nIn aIn) ∧
      (aIn = 0 ∨ (DisjointFrom nIn (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
        ∀ nO aO, readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "next_out" = some nO →
          readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
          SeparatedSlices nIn aIn nO aO)) ∧
      (∃ ti, readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "total_in" = some ti) ∧
      (∀ l f, s4.regs.lookup "last" = some (.int .i32 l, .int .i32) →
        s4.regs.lookup "flush" = some (.int .i32 f, .int .i32) → l = 1 →
        f.toInt = 4 ∧ lft.toNat ≤ len.toNat ∧ len.toNat - lft.toNat = aIn)

/-- Emission-measure facts after `flush_pending` relative to the loop-entry state `s0`. -/
def DsPostFlushE (prog : Prog) (s0 s4 : SymState) (flush : BitVec IntKind.i32.bits)
    (mb : BitVec IntKind.u32.bits) : Prop :=
  ∀ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (len : BitVec IntKind.u32.bits),
    s4.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) →
    readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    s4.regs.lookup "len" = some (.int .u32 len, .int .u32) →
    (∀ l, s4.regs.lookup "last" = some (.int .i32 l, .int .i32) → l = 0 → mb.toNat ≤ len.toNat ∨ 0 < len.toNat) ∧
    readField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    ∃ aIn, readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
      ∀ aInE, readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
        (deflateEmitTuple prog.tags s4.mem dw aIn flush.toInt).1 ≤
          (deflateEmitTuple prog.tags s0.mem dw aInE flush.toInt).1

/-- Footprint from loop entry to after `flush_pending`, in canonical form. -/
def DsPostFlushC (prog : Prog) (gEnv : Env) (s0 s4 : SymState) : Prop :=
  ∀ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (nOE : Val),
    s4.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) →
    readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    DeflateStateInv prog.tags gEnv s4.mem (.ptr sb soff) dw →
    readField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "next_out" = some nOE →
    DsCanon s0.mem s4.mem s4.os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) ∧
    ∀ nO4, readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "next_out" = some nO4 →
      PtrBlock nO4 = PtrBlock nOE

theorem ds_postflush_full {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s4 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hmid : DsMidB3 prog gEnv m0 os0 s0 n s4) :
    DsPostFlush prog gEnv m0 os0 s4 ∧ DsPostFlushIn prog gEnv s4 ∧ storedLoopMeas prog.tags s4 < n ∧
      s4.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
      s4.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧ DsPostFlushE prog s0 s4 flush mb ∧
      DsPostFlushC prog gEnv s0 s4 ∧ StoredLoopState prog gEnv m0 os0 s0.mem s4.mem s4.os stBid flush ∧
      (∀ sb soff a a', readField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
        readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_out" = some a' →
        readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "avail_out" = some a → a < a') := by
  have hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  obtain ⟨s3, hB2, hr4, _, stB3, sb3, soff3, hsr3, hstrm3, hpre3, hpost3⟩ := hmid
  obtain ⟨s2, hB1, hr3, _, ho3, stB2, pb, p, m1, m2, m3, x1, x2, x3, x4, hsr2, hpb2, hpd2, _, hw1, hw2, hw3, hw4⟩ :=
    hB2
  obtain ⟨sh, hA, hr2, _, stB1, sl, lastv, hsrh, _, hsl, hpost⟩ := hB1
  obtain ⟨_, _, hregsA, stA, flA, mbA, sbA, soffA, lenA, leftA, hvA, allA, lastA, bvA, aInA, aOutA, ssA, bksA, hsA, hflA, hmbA,
    hlenA, hleftA, hhaveA, hallA, hlastA, hstL, hmeasA, hstrmA, hbvA, haiA, haoA, hssA, hbksA, hleA, hhvA, hLA, hlenvA, hall01, hallIff, hnob, hlastv⟩ := hA
  have eA : stA = stBid := by
    have := hsA.symm.trans hs0s; cases this; rfl
  subst stA
  have hsh_s : sh.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := (hregsA "s" (by decide)).trans hs0s
  have e1 : stB1 = stBid := by
    have := hsrh.symm.trans hsh_s; cases this; rfl
  subst stB1
  have e2 : stB2 = stBid := by
    rw [hr2] at hsr2; have := hsr2.symm.trans hsh_s; cases this; rfl
  subst stB2
  have e3 : stB3 = stBid := by
    rw [hr3, hr2] at hsr3; have := hsr3.symm.trans hsh_s; cases this; rfl
  subst stB3
  obtain ⟨⟨_, hos2, hlib2, sPtr, bufPtr, storedLen, lst, strmPtr, dw, pend, bv, pend', hargs, hsp, hinv_h,
    hinv2, r_pd, r_bv, r_pd', hpend', r_bv0, _, hflds, hfp, _, _⟩, hfz2⟩ := hpost
  subst hsp
  have est : dw.stBid = stBid := by
    have := congrArg List.head? hargs
    simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at this
    exact this.symm
  have esl : storedLen = sl := by
    obtain ⟨_, t1⟩ := List.cons.inj hargs
    obtain ⟨_, t2⟩ := List.cons.inj t1
    obtain ⟨e, _⟩ := List.cons.inj t2
    cases e; rfl
  subst esl
  obtain ⟨hlibh, dwL, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE, raoE,
    htc, hinvL, hx, _, hpendL, htiL, hto, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol, hwr, hfz,
    hbsE, hemit, haccL, hmsgE, hporE, hfrE, _, _, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hstL
  have edw : dwL = dw := (ds_dw_unique hinv_h.1 hinvL.1 (est.trans hstd)).symm
  subst dwL
  have estrm : strmPtr = .ptr sbL soffL := by
    have := hinv_h.1.2.2.2.2.2.2.2.1.symm.trans hinvL.1.2.2.2.2.2.2.2.1
    exact Option.some.inj this
  subst estrm
  have esbA : sbA = sbL ∧ soffA = soffL := by
    have := hstrmA.symm.trans (hstd ▸ hinvL.1.2.2.2.2.2.2.2.1)
    cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := esbA
  have eaO : aOut = aOutA := Option.some.inj (rao.symm.trans haoA)
  subst eaO
  have epd : pend = 0 := Option.some.inj (r_pd.symm.trans hpendL)
  subst epd
  have ebv : bv = bvA := Option.some.inj (r_bv.symm.trans (est ▸ hbvA))
  subst ebv
  have hsym2 : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    have : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "sym_next" =
        readNatField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "sym_next" := by
      unfold readNatField?; rw [hflds "sym_next" (by decide)]
    rw [this]; exact hx.2.1
  have epb : pb = dw.pbufBid := by
    rcases hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r3, _⟩
    have := hpb2.symm.trans (est ▸ r3)
    cases this; rfl
  subst epb
  obtain ⟨i1, l1, e1, y1⟩ := ds_write_step hinv2 (hos2 ▸ hlib2) hsbo hsym2 hw1
  obtain ⟨i2, l2, e2, y2⟩ := ds_write_step i1 l1 hsbo y1 hw2
  obtain ⟨i3, l3, e3, y3⟩ := ds_write_step i2 l2 hsbo y2 hw3
  obtain ⟨i4, l4, e4, y4⟩ := ds_write_step i3 l3 hsbo y3 hw4
  have hnd := hinvL.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hs23 : ∀ b, b ≠ dw.pbufBid → s3.mem.blocks b = s2.mem.blocks b := fun b h2 =>
    (e4 b h2).trans ((e3 b h2).trans ((e2 b h2).trans (e1 b h2)))
  have hst23 := hs23 _ hnd.1.2.2.2
  have hframe : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → (sh.mem.blocks b).isSome →
      s3.mem.blocks b = sh.mem.blocks b := fun b h1 h2 hs =>
    (hs23 b h2).trans (hfp.1 b hs (fun h => h.elim h1 h2))
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsbS : (sh.mem.blocks sbA).isSome := by
    rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq; simp [hsblk]
  have hsbE := hframe sbA hsb'.1 hsb'.2.2.2.2 hsbS
  -- st fields: s3 = s2 = sh (except bit-buffer/pending)
  have hst_sh : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readField? prog.tags s3.mem (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (readField?_congr_block _ hst23).trans (hflds fld hf)
  have e3s : sbA = sb3 ∧ soffA = soff3 := by
    have := hstrm3.symm.trans (est ▸ ((hst_sh "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1))
    cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e3s
  obtain ⟨⟨_, hos4, hlib4, strmP, sb', soff', dw', nextOut, nextOut', availOut, availOut', pd3, pd4, bv3, bv4,
    hargs', hsp', hinv3', hinv4, hacc4, hzfl4, hstun, r_no, r_ao, r_no', r_ao', r_pd3, r_pd4, r_bv3, r_bv4, hbveq, _, hao4, hpd4, hpz4, _,
    hlenpos, hpres4, hfr4, _, _⟩, hfz4⟩ := hpost3
  subst hsp'
  have esb' : sbA = sb' ∧ soffA = soff' := by
    have := (List.cons.inj hargs').1; cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := esb'
  have edw' : dw' = dw := by
    refine ds_dw_unique hinv3'.1 i4.1 ?_
    have := hinv3'.1.2.2.1.symm.trans i4.1.2.2.1
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
    exact this
  subst dw'
  have eao3 : availOut = aOut := Option.some.inj (r_ao.symm.trans ((readNatField?_congr_block _ hsbE).trans rao))
  subst availOut
  have epd3 : pd3 = pend' := Option.some.inj (r_pd3.symm.trans ((readNatField?_congr_block _ hst23).trans r_pd'))
  subst pd3
  have ebv3 : bv3 = 0 := by
    have := readNatField?_of_readIntField?_nonneg ((readIntField?_congr_block _ hst23).trans r_bv0) (by decide)
    exact Option.some.inj (r_bv3.symm.trans this)
  subst ebv3
  have eno3 : nextOut = nOut := Option.some.inj (r_no.symm.trans ((readField?_congr_block _ hsbE).trans rno))
  subst nextOut
  have hpab : (pend' + (if (0 : Nat) = 16 then 2 else if 8 ≤ (0 : Nat) then 1 else 0)) = pend' := by simp
  have hhdr : pend' = (bv + 42) / 8 := by rw [hpend', hsl]; omega
  have hmin : min pend' aOut = pend' := Nat.min_eq_left (by omega)
  rw [hpab, hmin] at hao4 hlenpos hpd4
  obtain ⟨ob, ooff, hob, hno', hrdO, hpresO, _⟩ := hlenpos (by omega)
  have hdisO : DisjointFrom nOut (fun b => b ∈ dw.ownedList ∨ b = sbA) := by
    intro b hb
    rcases Nat.lt_or_ge aOut aOE with hlt | hge
    · obtain ⟨ob, ooff, rfl, rfl, _, _⟩ := hnol hlt
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact (ds_or0 hdisjO (by omega)) _ rfl
    · rw [hnoe (by omega)] at hb; exact (ds_or0 hdisjO (by omega)) b hb
  have hdis : DisjointFrom nextOut' (fun b => b ∈ dw.ownedList ∨ b = sbA) := by
    intro b hb
    rw [hno'] at hb
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    exact hdisO _ (by rw [hob]; rfl)
  have hrf4 : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used"] : List String) →
      readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
    refine (hstun fld ?_).trans (hst_sh fld ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, hf.1⟩
  have hregs4 : s4.regs = sh.regs := by rw [hr4, hr3, hr2]
  rw [← est] at hsh_s hssA hbksA
  -- `Writable` at the new `next_out` (from the pre-call writability and metadata preservation)
  obtain ⟨_, strmP3, sb3', soff3', dw3, nOut3, aOut3, hargs3, hsp3, htc3, _, _, _, rno3, rao3, hwr3, _⟩ := hpre3
  subst hsp3
  have e3' : sbA = sb3' ∧ soffA = soff3' := by
    have := (List.cons.inj hargs3).1; cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e3'
  have enO3 := Option.some.inj (rno3.symm.trans r_no)
  have eaO3 := Option.some.inj (rao3.symm.trans r_ao)
  subst nOut3 aOut3
  have hwr3' : Writable s3.mem nOut aOut := by
    rcases hwr3 with h0 | ⟨hw, _⟩
    · omega
    · exact hw
  have hwr4 : Writable s4.mem nextOut' (aOut - pend') := by
    rcases hwr3' with ⟨ob', ooff', blk3, hp, hb3, hperm3, hin3⟩
    rw [hob] at hp; cases hp
    obtain ⟨blk4, hb4, m1', _, m3', _, _⟩ := hpresO.1 blk3 hb3
    have hsz := blk3.sizeLt; rw [ptrDiffLimit_val] at hsz
    obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hin3
    have hto' : (Int64.ofInt (ooff.toInt + (pend' : Int))).toInt = ooff.toInt + pend' :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [hno']
    refine ⟨ob, _, blk4, rfl, hb4, m3'.trans hperm3, inBounds_iff.mpr ⟨by rw [hto']; omega, ?_⟩⟩
    rw [hto', m1']
    omega
  -- `0 ≤ block_start` (level 0)
  have hlvl_sh : readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    obtain ⟨sPl, fll, hargsl, hlvl⟩ := hpreE.1.2
    have esp : sPl = .ptr stBid 0 := by
      have := (List.cons.inj hargsl).1; rw [hstd]; exact this.symm
    subst esp
    have : readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "level" =
        readIntField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "level" := by
      unfold readIntField?; rw [hfz "level" (by decide)]
    rw [this, ← hstd]; exact hlvl
  have hbks0 : 0 ≤ bksA := by
    rcases hinvL.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lkS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q7, _⟩
    rcases hinvL.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lf, _, _, _, _, _, hlf, _⟩
    exact ((hinvL.2.2.2 _ _ _ _ _ q7 hlvl_sh hlf hbksA hssA).1 rfl).2
  have hlvl4 : readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    unfold readIntField?; rw [hrf4 "level" (by decide)]; exact hlvl_sh
  have hlf4 : ∃ lf, readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      lf ≠ -2 := by
    obtain ⟨lf, hlf, hne⟩ := hx.1
    refine ⟨lf, ?_, hne⟩
    unfold readIntField?; rw [hrf4 "last_flush" (by decide)]; exact hlf
  -- window facts at `s4`
  have hwinfacts : readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) ∧
      (∃ wblk : Block, s4.mem.blocks dw.winBid = some wblk ∧ ssA ≤ wblk.size ∧
        ∀ j < ssA, ∃ u : UInt8, wblk.bytes j = .byte u) := by
    rcases hinv4.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, winSize, _, _, _, _, _, _, _, _, _, w10, w11, _, _, _, _, _,
      _, _, _, _, ssS, _, lkS, _, _, _, _, _, _, _, hwS, wblk, _, _, _, _, q5, _, _, _, _, _, _, _, _, _, _,
      _, e2, _, e4, _, _, _, _, _, _, _, _, wb, wbytes⟩
    have hss4 : readNatField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ssA := by
      unfold readNatField?; rw [hrf4 "strstart" (by decide)]; exact hssA
    have ess : ssS = ssA := Option.some.inj (q5.symm.trans hss4)
    subst ess
    obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
    rw [wb] at hwb'; cases hwb'
    exact ⟨w10, wblk, wb, by omega, fun j hj => wbytes j (by omega)⟩
  -- accumulators
  have hacc_sh : StreamAccumulatorsInit prog.tags sh.mem (.ptr sbA soffA) := by
    obtain ⟨stE, flE, hargsE, haccE⟩ := hpreE.2
    have eE : stE = dw.stBid := by
      have := (List.cons.inj hargsE).1; cases this; rfl
    subst eE
    exact haccL (haccE _ _ hstrmE)
  have hacc3 : StreamAccumulatorsInit prog.tags s3.mem (.ptr sbA soffA) :=
    (hacc_sh.congr_block (hfp.1 sbA hsbS (fun h => h.elim hsb'.1 hsb'.2.2.2.2))).congr_block
      (hs23 sbA hsb'.2.2.2.2)
  refine ⟨⟨dw, sbA, soffA, leftA, lenA, hvA, ssA, bksA, nextOut', availOut', by rw [hregs4]; exact hsh_s,
    by rw [hregs4]; exact hleftA, by rw [hregs4]; exact hlenA, by rw [hregs4]; exact hhaveA, hLA,
    by rw [hlenvA]; exact Nat.min_le_right _ _, by rw [hao4, hhvA, hhdr],
    (hrf4 "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1, hinv4, hlib4, hsbo,
    by unfold readNatField?; rw [hrf4 "strstart" (by decide)]; exact hssA,
    by unfold readIntField?; rw [hrf4 "block_start" (by decide)]; exact hbksA,
    r_no', r_ao', by rw [hao4]; exact hwr4, hdis, hbks0, fw_typedCell_meta' htc3 hpres4, hacc4 hacc3,
    hwinfacts.1, hwinfacts.2, hlvl4, hlf4⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · have hstrm4m : readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sbA soffA) :=
      (hrf4 "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1
    have hm4 : storedLoopMeas prog.tags s4 = availOut' := by
      unfold storedLoopMeas; rw [hregs4, hsh_s]; dsimp only; rw [hstrm4m]; dsimp only; rw [r_ao']; rfl
    have hmsh : storedLoopMeas prog.tags sh = aOut := by
      unfold storedLoopMeas; rw [hsh_s]; dsimp only; rw [hinvL.1.2.2.2.2.2.2.2.1]; dsimp only; rw [rao]; rfl
    rw [← hmeasA, hm4, hmsh, hao4]
    omega
  · rw [hregs4, hregsA "flush" (by decide), hr0]; rfl
  · rw [hregs4]; exact (hregsA "s" (by decide)).trans hs0s
  · intro dw2 sb2 soff2 len2 hs2 hstrm2 hn2
    rw [hregs4] at hs2 hn2
    have est2 : dw2.stBid = dw.stBid := by
      have := hs2.symm.trans hsh_s
      simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
      exact this
    have hstrm4 : readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sbA soffA) :=
      (hrf4 "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1
    rw [est2] at hstrm2
    have es := Option.some.inj (hstrm2.symm.trans hstrm4)
    simp only [Val.ptr.injEq] at es
    obtain ⟨es1, es2⟩ := es
    subst sb2 soff2
    have en := hn2.symm.trans hlenA
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at en
    subst en
    have efl : flA = flush := by
      have := hflA.symm.trans (by rw [hr0]; rfl : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32))
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at this
      exact this
    have emb : mbA = mb := by
      have := hmbA.symm.trans (by rw [hr0]; rfl : s0.regs.lookup "min_block" = some (.int .u32 mb, .int .u32))
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at this
      exact this
    subst efl emb
    refine ⟨fun l hl h0 => ?_, by rw [est2]; exact hstrmE, aIn, ?_, fun aInE' hE => ?_⟩
    · rw [hregs4] at hl
      have el := hl.symm.trans hlastA
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el
      subst el
      refine Classical.byContradiction (fun hc => ?_)
      apply hnob
      refine ⟨by omega, ?_⟩
      by_cases hf4 : flA.toInt = 4
      · rcases hall01 with ha | ha
        · exact Or.inr (Or.inr ha)
        · exfalso; rw [hlastv] at h0; simp only [hf4, ha, and_self, ↓reduceIte] at h0; exact absurd h0 (by decide)
      · exact Or.inl ⟨by omega, hf4⟩
    · unfold readNatField?; rw [hzfl4 "avail_in" (by simp), readField?_congr_block _ hsbE]; exact rai
    · have e := Option.some.inj (hE.symm.trans raiE)
      subst e
      have hN : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used"] : List String) →
          readNatField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld =
            readNatField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
        unfold readNatField?; rw [hrf4 fld hf]
      have hI : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used"] : List String) →
          readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld =
            readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
        unfold readIntField?; rw [hrf4 fld hf]
      have heq : (deflateEmitTuple prog.tags s4.mem dw aIn flA.toInt).1 =
          (deflateEmitTuple prog.tags sh.mem dw aIn flA.toInt).1 := by
        simp only [deflateEmitTuple]
        rw [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
          hN "strstart" (by decide), hI "block_start" (by decide)]
      have hdw : ∀ m a f, deflateEmitTuple prog.tags m dw2 a f = deflateEmitTuple prog.tags m dw a f :=
        fun _ _ _ => by unfold deflateEmitTuple; rw [est2]
      rw [hdw, hdw, heq]; exact hemit
  · intro dw2 sb2 soff2 nOE2 hs2 hstrm2 hinv2' hnoE2
    rw [hregs4] at hs2
    have est2 : dw2.stBid = dw.stBid := by
      have := hs2.symm.trans hsh_s
      simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
      exact this
    have edw2 := ds_dw_unique hinv2'.1 hinv4.1 est2
    subst edw2
    have hstrm4 : readField? prog.tags s4.mem (.ptr dw2.stBid 0) "internal_state" "strm" = some (.ptr sbA soffA) :=
      (hrf4 "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1
    have es := Option.some.inj (hstrm2.symm.trans hstrm4)
    simp only [Val.ptr.injEq] at es
    obtain ⟨es1, es2⟩ := es
    subst sb2 soff2
    have e := Option.some.inj (hnoE2.symm.trans rnoE)
    subst e
    have hob' : PtrBlock nOut = some ob := by rw [hob]; rfl
    have hnOE : PtrBlock nOE2 = some ob := by
      rcases Nat.lt_or_ge aOut aOE with hlt | hge
      · obtain ⟨ob2, ooff2, e1, e2, _, _⟩ := hnol hlt
        rw [e2] at hob'; rw [e1]; exact hob'
      · rw [← hnoe (by omega)]; exact hob'
    have hpbS : dw2.pbufBid ∈ dw2.ownedList := by simp [DeflateWitness.ownedList]
    have hsbpb : sbA ≠ dw2.pbufBid := hsb'.2.2.2.2
    -- loop entry → loop head
    obtain ⟨mrE, mbE, hleE1, hsubE⟩ := hleE
    have c1 : DsCanon s0.mem sh.mem sh.os sbA soffA (fun b => b ∈ dw2.ownedList ∨ PtrBlock nOE2 = some b) :=
      ds_canon_of_sub hleE1 (fun b h => (hsubE b h).elim Or.inl
        (fun h' => Or.inr (h'.elim Or.inl (fun hp => Or.inr hp.2)))) hporE
    -- `_tr_stored_block`
    obtain ⟨dwF2, _, hleT⟩ := hfz2
    rw [hos2] at hleT
    have c2 : DsCanon sh.mem s2.mem sh.os sbA soffA (fun b => b ∈ dw2.ownedList ∨ PtrBlock nOE2 = some b) :=
      ds_canon hleT (fun x hs h1 h2 => hfp.1 x hs (fun h => h2 (Or.inl (by
          rcases h with rfl | rfl <;> simp [DeflateWitness.ownedList]))))
        (ds_por_of_eq (hfp.1 sbA hsbS (fun h => h.elim hsb'.1 hsb'.2.2.2.2)))
    -- the four length bytes
    rcases hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb0, _⟩
    obtain ⟨_, _, hb1⟩ := writeVal_blocks_eq hpb0 hw1
    obtain ⟨_, _, hb2⟩ := writeVal_blocks_eq hb1 hw2
    obtain ⟨_, _, hb3⟩ := writeVal_blocks_eq hb2 hw3
    have hwc : ∀ {ma mb' : Mem} {off : Int64} {x : BitVec IntKind.u8.bits} {blk : Block},
        ma.blocks dw2.pbufBid = some blk → Sem.writeVal ma dw2.pbufBid off dsBytefTy (.int .u8 x) = some mb' →
        DsCanon ma mb' sh.os sbA soffA (fun b => b ∈ dw2.ownedList ∨ PtrBlock nOE2 = some b) :=
      fun hb hw => ds_canon_of_sub (ds_eff_writeVal hb hw)
        (fun b h => Or.inr (Or.inl (by
          rcases h with ⟨r, hr, _⟩ | h
          · simp at hr
          · rw [h]; exact hpbS)))
        (ds_por_of_eq (writeVal_blocks_ne hw hsbpb))
    have c3 := ds_canon_trans (ds_canon_trans (ds_canon_trans (hwc hpb0 hw1) (hwc hb1 hw2)) (hwc hb2 hw3))
      (hwc hb3 hw4)
    -- `flush_pending`
    obtain ⟨sbF, soffF, dwF4, nOF, aOF, pdF, bvF, mr4, mb4, hargsF, hinvF, hnoF, _, _, hbvF, hle4, hsub4, _hErr4⟩ := hfz4
    have eF := (List.cons.inj hargsF).1
    simp only [Val.ptr.injEq] at eF
    obtain ⟨eF1, eF2⟩ := eF
    subst sbF soffF
    have edF : dwF4 = dw2 := ds_dw_unique hinvF.1 i4.1 (by
      have := hinvF.1.2.2.1.symm.trans i4.1.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
      exact this)
    subst edF
    have ebF := Option.some.inj (hbvF.symm.trans r_bv3)
    subst ebF
    have enF := Option.some.inj (hnoF.symm.trans r_no)
    subst enF
    rw [hos4] at hle4
    have c4 : DsCanon s3.mem s4.mem s3.os sbA soffA (fun b => b ∈ dwF4.ownedList ∨ PtrBlock nOE2 = some b) :=
      ds_canon_of_sub hle4 (fun b h => by
        rcases hsub4 b h with h1 | h1 | ⟨h1, _⟩ | ⟨_, h1⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by rw [h1]; simp [DeflateWitness.ownedList]))
        · exact absurd h1 (by decide)
        · rw [hob'] at h1; exact Or.inr (Or.inr (by rw [hnOE, h1])))
        hpres4
    have hos23 : s3.os = sh.os := ho3.trans hos2
    rw [hos23] at c4
    rw [hos4, hos23]
    refine ⟨ds_canon_trans (ds_canon_trans (ds_canon_trans c1 c2) c3) c4, fun nO4 hn4 => ?_⟩
    have := Option.some.inj (hn4.symm.trans r_no')
    subst this
    rw [hno', hnOE]; rfl
  · have hCC : DsPostFlushC prog gEnv s0 s4 := by
      intro dw2 sb2 soff2 nOE2 hs2 hstrm2 hinv2' hnoE2
      rw [hregs4] at hs2
      have est2 : dw2.stBid = dw.stBid := by
        have := hs2.symm.trans hsh_s
        simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
        exact this
      have edw2 := ds_dw_unique hinv2'.1 hinv4.1 est2
      subst edw2
      have hstrm4 : readField? prog.tags s4.mem (.ptr dw2.stBid 0) "internal_state" "strm" = some (.ptr sbA soffA) :=
        (hrf4 "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1
      have es := Option.some.inj (hstrm2.symm.trans hstrm4)
      simp only [Val.ptr.injEq] at es
      obtain ⟨es1, es2⟩ := es
      subst sb2 soff2
      have e := Option.some.inj (hnoE2.symm.trans rnoE)
      subst e
      have hob' : PtrBlock nOut = some ob := by rw [hob]; rfl
      have hnOE : PtrBlock nOE2 = some ob := by
        rcases Nat.lt_or_ge aOut aOE with hlt | hge
        · obtain ⟨ob2, ooff2, e1, e2, _, _⟩ := hnol hlt
          rw [e2] at hob'; rw [e1]; exact hob'
        · rw [← hnoe (by omega)]; exact hob'
      have hpbS : dw2.pbufBid ∈ dw2.ownedList := by simp [DeflateWitness.ownedList]
      have hsbpb : sbA ≠ dw2.pbufBid := hsb'.2.2.2.2
      -- loop entry → loop head
      obtain ⟨mrE, mbE, hleE1, hsubE⟩ := hleE
      have c1 : DsCanon s0.mem sh.mem sh.os sbA soffA (fun b => b ∈ dw2.ownedList ∨ PtrBlock nOE2 = some b) :=
        ds_canon_of_sub hleE1 (fun b h => (hsubE b h).elim Or.inl
          (fun h' => Or.inr (h'.elim Or.inl (fun hp => Or.inr hp.2)))) hporE
      -- `_tr_stored_block`
      obtain ⟨dwF2, _, hleT⟩ := hfz2
      rw [hos2] at hleT
      have c2 : DsCanon sh.mem s2.mem sh.os sbA soffA (fun b => b ∈ dw2.ownedList ∨ PtrBlock nOE2 = some b) :=
        ds_canon hleT (fun x hs h1 h2 => hfp.1 x hs (fun h => h2 (Or.inl (by
            rcases h with rfl | rfl <;> simp [DeflateWitness.ownedList]))))
          (ds_por_of_eq (hfp.1 sbA hsbS (fun h => h.elim hsb'.1 hsb'.2.2.2.2)))
      -- the four length bytes
      rcases hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb0, _⟩
      obtain ⟨_, _, hb1⟩ := writeVal_blocks_eq hpb0 hw1
      obtain ⟨_, _, hb2⟩ := writeVal_blocks_eq hb1 hw2
      obtain ⟨_, _, hb3⟩ := writeVal_blocks_eq hb2 hw3
      have hwc : ∀ {ma mb' : Mem} {off : Int64} {x : BitVec IntKind.u8.bits} {blk : Block},
          ma.blocks dw2.pbufBid = some blk → Sem.writeVal ma dw2.pbufBid off dsBytefTy (.int .u8 x) = some mb' →
          DsCanon ma mb' sh.os sbA soffA (fun b => b ∈ dw2.ownedList ∨ PtrBlock nOE2 = some b) :=
        fun hb hw => ds_canon_of_sub (ds_eff_writeVal hb hw)
          (fun b h => Or.inr (Or.inl (by
            rcases h with ⟨r, hr, _⟩ | h
            · simp at hr
            · rw [h]; exact hpbS)))
          (ds_por_of_eq (writeVal_blocks_ne hw hsbpb))
      have c3 := ds_canon_trans (ds_canon_trans (ds_canon_trans (hwc hpb0 hw1) (hwc hb1 hw2)) (hwc hb2 hw3))
        (hwc hb3 hw4)
      -- `flush_pending`
      obtain ⟨sbF, soffF, dwF4, nOF, aOF, pdF, bvF, mr4, mb4, hargsF, hinvF, hnoF, _, _, hbvF, hle4, hsub4, _hErr4⟩ := hfz4
      have eF := (List.cons.inj hargsF).1
      simp only [Val.ptr.injEq] at eF
      obtain ⟨eF1, eF2⟩ := eF
      subst sbF soffF
      have edF : dwF4 = dw2 := ds_dw_unique hinvF.1 i4.1 (by
        have := hinvF.1.2.2.1.symm.trans i4.1.2.2.1
        simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
        exact this)
      subst edF
      have ebF := Option.some.inj (hbvF.symm.trans r_bv3)
      subst ebF
      have enF := Option.some.inj (hnoF.symm.trans r_no)
      subst enF
      rw [hos4] at hle4
      have c4 : DsCanon s3.mem s4.mem s3.os sbA soffA (fun b => b ∈ dwF4.ownedList ∨ PtrBlock nOE2 = some b) :=
        ds_canon_of_sub hle4 (fun b h => by
          rcases hsub4 b h with h1 | h1 | ⟨h1, _⟩ | ⟨_, h1⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl (by rw [h1]; simp [DeflateWitness.ownedList]))
          · exact absurd h1 (by decide)
          · rw [hob'] at h1; exact Or.inr (Or.inr (by rw [hnOE, h1])))
          hpres4
      have hos23 : s3.os = sh.os := ho3.trans hos2
      rw [hos23] at c4
      rw [hos4, hos23]
      refine ⟨ds_canon_trans (ds_canon_trans (ds_canon_trans c1 c2) c3) c4, fun nO4 hn4 => ?_⟩
      have := Option.some.inj (hn4.symm.trans r_no')
      subst this
      rw [hno', hnOE]; rfl
    have efl : flA = flush := by
      have := hflA.symm.trans (by rw [hr0]; rfl : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32))
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at this
      exact this
    subst efl
    have hosE : s4.os = sh.os := hos4.trans (ho3.trans hos2)
    rw [hosE]
    have hlib4' := hlib4
    rw [hosE] at hlib4'
    have hstrm4 : readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sbA soffA) :=
      (hrf4 "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1
    obtain ⟨hC4, _⟩ := hCC dw sbA soffA nOE (by rw [hregs4]; exact hsh_s) hstrm4 hinv4 rnoE
    rw [hosE] at hC4
    have hob' : PtrBlock nOut = some ob := by rw [hob]; rfl
    have hnOE : PtrBlock nOE = some ob := by
      rcases Nat.lt_or_ge aOut aOE with hlt | hge
      · obtain ⟨ob2, ooff2, e1, e2, _, _⟩ := hnol hlt
        rw [e2] at hob'; rw [e1]; exact hob'
      · rw [← hnoe (by omega)]; exact hob'
    have hz : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) →
        readField? prog.tags s4.mem (.ptr sbA soffA) "z_stream_s" fld =
          readField? prog.tags sh.mem (.ptr sbA soffA) "z_stream_s" fld := fun fld hf =>
      (hzfl4 fld hf).trans (readField?_congr_block _ hsbE)
    have hN : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used"] : List String) →
        readNatField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
      unfold readNatField?; rw [hrf4 fld hf]
    have hI : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used"] : List String) →
        readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
      unfold readIntField?; rw [hrf4 fld hf]
    have hpd0 : pd4 = 0 := by rw [hpd4]; omega
    subst hpd0
    -- entry precondition: the input block exists at entry
    have hpreE' := hpreE
    obtain ⟨⟨⟨_, sPE, flE, strmPE, sbE, soffE, dwE, nIE, nOE', aIE, aOE', hargsE, hspE, hstrmPE, _, _, _, hinvE, _, _, _, _, _, _, _, _, _, _,
      r_niE, r_aiE, r_noE, r_aoE, _, hwrE, _, hin_orE, _, _⟩, _⟩, _⟩ := hpreE'
    subst hstrmPE hspE
    have eE : dwE.stBid = dw.stBid := by
      have := (List.cons.inj hargsE).1
      simp only [Val.ptr.injEq, and_true] at this
      exact this.symm
    have esE := Option.some.inj (hinvE.1.2.2.2.2.2.2.2.1.symm.trans (by rw [eE]; exact hstrmE))
    simp only [Val.ptr.injEq] at esE
    obtain ⟨esE1, esE2⟩ := esE
    subst sbE soffE
    have e1 := Option.some.inj (r_niE.symm.trans rniE)
    have e2 := Option.some.inj (r_aiE.symm.trans raiE)
    have e3 := Option.some.inj (r_noE.symm.trans rnoE)
    subst nIE aIE nOE'
    -- input block preservation helper (outside ob) and output-range preservation
    have hwrsh : Writable sh.mem nOut aOut := by
      rcases hwr with h0 | h
      · omega
      · exact h
    have hob3 : s3.mem.blocks ob = sh.mem.blocks ob := by
      have hnS := hdisO ob hob'
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
      obtain ⟨_, _, blkS, hpS, hbS, _⟩ := hwrsh
      rw [hob] at hpS; cases hpS
      exact hframe _ hnS.1.1 hnS.1.2.2.2.2 (by rw [hbS]; rfl)
    have hpor_sh4 : PreservesOutsideRange sh.mem s4.mem ob ooff aOut :=
      (ds_por_of_eq hob3).trans hpresO
    have hsubO := ds_out_subrange haOle (by rw [← hob]; exact hnoe) (by rw [← hob]; exact hnol)
    have hsubI := ds_in_subrange haIle hnie hnil
    have hother_sh4 : ∀ b, ¬ (b ∈ dw.ownedList ∨ b = sbA) → b ≠ ob → (sh.mem.blocks b).isSome = true →
        s4.mem.blocks b = sh.mem.blocks b := by
      intro b hnS hbo hsome
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
      have h3 := hframe b hnS.1.1 hnS.1.2.2.2.2 hsome
      have h4 : s4.mem.blocks b = s3.mem.blocks b := hfr4.1 b (by rw [h3]; exact hsome) (by
        rintro (e | e | ⟨hc, _⟩ | ⟨_, hc⟩)
        · exact hnS.2 e
        · exact hnS.1.1 e
        · exact absurd hc (by decide)
        · rw [hob'] at hc; exact hbo (Option.some.inj hc).symm)
      exact h4.trans h3
    -- output relation
    have hrelsh : DsOutRel s0.mem sh.mem nOE aOE nOut aOut := by
      refine ⟨haOle, fun h => ⟨hnoe h, fun _ b0 o0 hb0 => ds_por_of_eq ?_⟩, hnol⟩
      have hb : PtrBlock nOE = some b0 := by rw [hb0]; rfl
      have hnS := (ds_or0 hdisjO (by omega)) b0 hb
      have hwrE' : Writable s0.mem nOE aOE := by
        rw [Option.some.inj (r_aoE.symm.trans raoE)] at hwrE
        rcases hwrE with h0 | hw
        · rcases hwr with h1 | _
          · omega
          · omega
        · exact hw
      obtain ⟨_, _, blkE, hpE, hbE, _⟩ := hwrE'
      rw [hpE] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact hfrE.1 _ (by rw [hbE]; rfl) (by
        rintro (e | e | ⟨hc, _⟩)
        · exact hnS (Or.inr e)
        · exact hnS (Or.inl e)
        · omega)
    have hrel3 : DsOutRel s0.mem s3.mem nOE aOE nOut aOut := ds_out_frame hrelsh (fun b hb => by
      rw [hnOE] at hb; cases hb; exact hob3)
    rw [hob] at hrel3 hwr3'
    have hout := ds_out_write hrel3 (k := pend') (by rw [← hmin]; exact Nat.min_le_right _ _) hwr3' (by rw [← hob]; exact hrdO) hpresO
    rw [← hno', ← hao4] at hout
    have heq : (deflateEmitTuple prog.tags s4.mem dw aIn flA.toInt).1 =
        (deflateEmitTuple prog.tags sh.mem dw aIn flA.toInt).1 := by
      simp only [deflateEmitTuple]
      rw [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
        hN "strstart" (by decide), hI "block_start" (by decide)]
    have hsoff : 0 ≤ soffA.toInt := by
      obtain ⟨_, _, blkT, hpT, _, _, hinT, _⟩ := htc
      cases hpT
      exact (inBounds_iff.mp hinT).1
    have hfoot := ds_foot (aOut := availOut') (aOE := aOE) hC4 hinv4 hsoff hsbo
      (fun h => (ds_or0 hdisjO (by omega)) sbA h (Or.inr rfl)) (by
        have hp0 : 0 < pend' := by rw [hhdr]; omega
        have hpa : pend' ≤ aOut := by rw [← hmin]; exact Nat.min_le_right _ _
        rw [hao4]; exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hp0 hpa) hp0) haOle)
    obtain ⟨ti, hti⟩ := htiL
    refine ⟨⟨hlib4', dw, sbA, soffA, nInE, aInE, nOE, aOE, nIn, aIn, nextOut', availOut', est.symm, hpreE, hstrmE,
      rniE, raiE, rnoE, raoE, fw_typedCell_meta' htc3 hpres4, hinv4,
      ⟨hlf4, by rw [hN "sym_next" (by decide)]; exact hx.2.1, _, r_bv4, by rw [hbveq]; decide⟩, hpz4 rfl, r_pd4,
      ⟨ti, by unfold readNatField?; rw [hz "total_in" (by simp)]; exact hti⟩, (hacc4 hacc3).2.1,
      (hz "next_in" (by simp)).trans rni,
      by unfold readNatField?; rw [hz "avail_in" (by simp)]; exact rai, r_no', r_ao', haIle, hout.1, hnie,
      fun hlt => ?_, ?_, fun h => (hout.2.1 h).1, hout.2.2, Or.inr (by rw [hao4]; exact hwr4),
      fun fld hf => ?_, fun hlt bks' ss' h1 h2 => hbsE hlt bks' ss' (by rw [← hI "block_start" (by decide)]; exact h1)
        (by rw [← hN "strstart" (by decide)]; exact h2),
      Nat.le_trans (Nat.le_of_eq heq) hemit,
      fun hA => hacc4 (((haccL hA).congr_block (hfp.1 sbA hsbS (fun h => h.elim hsb'.1 hsb'.2.2.2.2))).congr_block
        (hs23 sbA hsb'.2.2.2.2)),
      (hz "msg" (by simp)).trans hmsgE, hfoot.1, hfoot.2.1, hfoot.2.2.1, hfoot.2.2.2.1, hsbo, hdisjO, hinE,
      hfoot.2.2.2.2, fun h0 => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE4⟩ := hfz4
        have hne_st := ds_errno_ne_owned hlibh hinvL (b := dw.stBid) (by simp [DeflateWitness.ownedList])
        have hne_pb := ds_errno_ne_owned hlibh hinvL (b := dw.pbufBid) (by simp [DeflateWitness.ownedList])
        have h3 := ds_errno_congr (m' := s3.mem) hErrE (fun hs => hframe _ (Ne.symm hne_st) (Ne.symm hne_pb) hs) h0
        have h4 := hE4 (by rw [ho3.trans hos2]; exact h3)
        rwa [hos4, ho3.trans hos2] at h4⟩, fun sb' soff' a a' h1 h2 h3 => ?_⟩
    · obtain ⟨ib, ioff, e1', e2', hrdI⟩ := hnil hlt
      rcases hinE with hE0 | ⟨hdE, hsepE⟩
      · omega
      refine ⟨ib, ioff, e1', e2', ds_readable_of_out_write hrdI (by rw [← e1']; exact hsepE) hsubO hpor_sh4
        (fun b hb hbo hsome => ?_)⟩
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact hother_sh4 ib (hdE ib (by rw [e1']; rfl)) hbo hsome
    · rcases hrdi with h0 | hrd
      · exact Or.inl h0
      rcases Nat.eq_zero_or_pos aIn with h0 | hpos
      · exact Or.inl h0
      right
      rcases hinE with hE0 | ⟨hdE, hsepE⟩
      · omega
      have hsepCur : SeparatedSlices nIn aIn nOE aOE := by
        rcases hsubI with ⟨rfl, rfl⟩ | ⟨ib0, io0, io, hniE, hni, hlo, hhi⟩
        · exact hsepE
        · rw [hni]; rw [hniE] at hsepE
          cases hnOEv : nOE with
          | ptr ob0 oo0 =>
            rw [hnOEv] at hsepE
            exact separatedSlices_subranges' hsepE hlo hhi (Int.le_refl _) (Int.le_refl _)
          | _ => simp [SeparatedSlices]
      refine ds_readable_of_out_write hrd hsepCur hsubO hpor_sh4 (fun b hb hbo hsome => ?_)
      have hbE : PtrBlock nInE = some b := by
        rcases hsubI with ⟨_, rfl⟩ | ⟨ib0, io0, io, hniE, hni, _, _⟩
        · exact hb
        · rw [hni] at hb; rw [hniE]; exact hb
      exact hother_sh4 b (hdE b hbE) hbo hsome
    · refine (hrf4 fld (fun hm => ?_)).trans (hfz fld hf)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact absurd hf (by decide)
    · rw [← est] at h1
      have e := Option.some.inj (h1.symm.trans hstrmE)
      simp only [Val.ptr.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst sb' soff'
      have ea := Option.some.inj (h2.symm.trans raoE)
      have eb := Option.some.inj (h3.symm.trans r_ao')
      subst ea eb
      have hp0 : 0 < pend' := by rw [hhdr]; omega
      have hpa : pend' ≤ aOut := by rw [← hmin]; exact Nat.min_le_right _ _
      rw [hao4]; exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hp0 hpa) hp0) haOle
  intro dw2 sb2 soff2 lft2 len2 hs2 hstrm2 hinv2' hl2 hn2
  rw [hregs4] at hs2 hl2 hn2
  have est2 : dw2.stBid = dw.stBid := by
    have := hs2.symm.trans hsh_s
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  have edw2 := ds_dw_unique hinv2'.1 hinv4.1 est2
  subst edw2
  have hstrm4 : readField? prog.tags s4.mem (.ptr dw2.stBid 0) "internal_state" "strm" = some (.ptr sbA soffA) :=
    (hrf4 "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1
  have es := Option.some.inj (hstrm2.symm.trans hstrm4)
  simp only [Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sb2 soff2
  have el := hl2.symm.trans hleftA
  have en := hn2.symm.trans hlenA
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el en
  subst el en
  have hz : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) →
      readField? prog.tags s4.mem (.ptr sbA soffA) "z_stream_s" fld =
        readField? prog.tags sh.mem (.ptr sbA soffA) "z_stream_s" fld := fun fld hf =>
    (hzfl4 fld hf).trans (readField?_congr_block _ hsbE)
  have hai4 : readNatField? prog.tags s4.mem (.ptr sbA soffA) "z_stream_s" "avail_in" = some aIn := by
    unfold readNatField?; rw [hz "avail_in" (by simp)]; exact rai
  have eaI : aInA = aIn := Option.some.inj (haiA.symm.trans rai)
  subst eaI
  have hob' : PtrBlock nOut = some ob := by rw [hob]; rfl
  have hnOE : PtrBlock nOE = some ob := by
    rcases Nat.lt_or_ge aOut aOE with hlt | hge
    · obtain ⟨ob2, ooff2, e1, e2, _, _⟩ := hnol hlt
      rw [e2] at hob'; rw [e1]; exact hob'
    · rw [← hnoe (by omega)]; exact hob'
  have hblk : ∀ b, PtrBlock nIn = some b → PtrBlock nInE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aInA aInE with hlt | hge
    · obtain ⟨ib, ioff, e1, e2, _⟩ := hnil hlt
      rw [e2] at hb; rw [e1]; exact hb
    · rw [← hnie (by omega)]; exact hb
  have hsubO := ds_out_subrange haOle (by rw [← hob]; exact hnoe) (by rw [← hob]; exact hnol)
  have hsubI := ds_in_subrange haIle hnie hnil
  have hwrsh : Writable sh.mem nOut aOut := by
    rcases hwr with h0 | h
    · omega
    · exact h
  have hob3 : s3.mem.blocks ob = sh.mem.blocks ob := by
    have hnS := hdisO ob hob'
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
    obtain ⟨_, _, blkS, hpS, hbS, _⟩ := hwrsh
    rw [hob] at hpS; cases hpS
    exact hframe _ hnS.1.1 hnS.1.2.2.2.2 (by rw [hbS]; rfl)
  have hpor_sh4 : PreservesOutsideRange sh.mem s4.mem ob ooff aOut :=
    (ds_por_of_eq hob3).trans hpresO
  refine ⟨nIn, aInA, (hz "next_in" (by simp)).trans rni, hai4, by split at hlenvA <;> omega, ?_, ?_, ?_, ?_⟩
  · rcases hrdi with h0 | hrd
    · exact Or.inl h0
    rcases Nat.eq_zero_or_pos aInA with h0 | hpos
    · exact Or.inl h0
    right
    rcases hinE with hE0 | ⟨hdE, hsepE⟩
    · omega
    have hsepCur : SeparatedSlices nIn aInA nOE aOE := by
      rcases hsubI with ⟨rfl, rfl⟩ | ⟨ib0, io0, io, hniE, hni, hlo, hhi⟩
      · exact hsepE
      · rw [hni]; rw [hniE] at hsepE
        cases hnOEv : nOE with
        | ptr ob0 oo0 =>
          rw [hnOEv] at hsepE
          exact separatedSlices_subranges' hsepE hlo hhi (Int.le_refl _) (Int.le_refl _)
        | _ => simp [SeparatedSlices]
    refine ds_readable_of_out_write hrd hsepCur hsubO hpor_sh4 (fun b hb hbo hsome => ?_)
    have hbE := hblk b hb
    have hnS := hdE b hbE
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
    have h3 := hframe b hnS.1.1 hnS.1.2.2.2.2 hsome
    have h4 : s4.mem.blocks b = s3.mem.blocks b := hfr4.1 b (by rw [h3]; exact hsome) (by
      rintro (e | e | ⟨hc, _⟩ | ⟨_, hc⟩)
      · exact hnS.2 e
      · exact hnS.1.1 e
      · exact absurd hc (by decide)
      · rw [hob'] at hc; exact hbo (Option.some.inj hc).symm)
    exact h4.trans h3
  · rcases Nat.eq_zero_or_pos aInA with h0 | hpos
    · exact Or.inl h0
    right
    rcases hinE with hE0 | ⟨hdE, hsepE⟩
    · omega
    refine ⟨fun b hb => hdE b (hblk b hb), fun nO aO hnO haO => ?_⟩
    have enO := Option.some.inj (hnO.symm.trans r_no')
    have eaO := Option.some.inj (haO.symm.trans r_ao')
    subst enO eaO
    have hsepCur : SeparatedSlices nIn aInA nOE aOE := by
      rcases hsubI with ⟨rfl, rfl⟩ | ⟨ib0, io0, io, hniE, hni, hlo, hhi⟩
      · exact hsepE
      · rw [hni]; rw [hniE] at hsepE
        cases hnOEv : nOE with
        | ptr ob0 oo0 =>
          rw [hnOEv] at hsepE
          exact separatedSlices_subranges' hsepE hlo hhi (Int.le_refl _) (Int.le_refl _)
        | _ => simp [SeparatedSlices]
    have hsepOut : SeparatedSlices nIn aInA (.ptr ob ooff) aOut := by
      rcases hsubO with ⟨rfl, rfl⟩ | ⟨ooff0, hnoE, hlo, hhi⟩
      · exact hsepCur
      · rw [hnoE] at hsepCur
        cases hnInv : nIn with
        | ptr ib0 io0 =>
          rw [hnInv] at hsepCur
          exact separatedSlices_subranges' hsepCur (Int.le_refl _) (Int.le_refl _) hlo hhi
        | _ => simp [SeparatedSlices]
    rw [hno']
    obtain ⟨_, _, blkS, hpS, _, _, hinS⟩ := hwrsh
    rw [hob] at hpS; cases hpS
    obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hinS
    have hlimO := blkS.sizeLt; rw [ptrDiffLimit_val] at hlimO
    have hpa : pend' ≤ aOut := by rw [← hmin]; exact Nat.min_le_right _ _
    have hti : (Int64.ofInt (ooff.toInt + (pend' : Nat))).toInt = ooff.toInt + (pend' : Nat) :=
      int64_ofInt_toInt (by omega) (by omega)
    cases hnInv : nIn with
    | ptr ib0 io0 =>
      rw [hnInv] at hsepOut
      exact separatedSlices_subranges' hsepOut (Int.le_refl _) (Int.le_refl _)
        (by rw [hti]; omega) (by rw [hti, hao4]; omega)
    | _ => simp [SeparatedSlices]
  · obtain ⟨ti, hti⟩ := htiL
    exact ⟨ti, by unfold readNatField?; rw [hz "total_in" (by simp)]; exact hti⟩
  · intro l f hl hf h1
    rw [hregs4] at hl hf
    have el := hl.symm.trans hlastA
    have ef := ((hregsA "flush" (by decide)).symm.trans hf).symm.trans hflA
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el ef
    subst el ef
    by_cases hc : f.toInt = 4 ∧ allA = 1
    · exact ⟨hc.1, hallIff.mp hc.2⟩
    · rw [hlastv] at h1; simp only [hc, ↓reduceIte] at h1; exact absurd h1 (by decide)

theorem ds_postflush {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s4 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hmid : DsMidB3 prog gEnv m0 os0 s0 n s4) :
    DsPostFlush prog gEnv m0 os0 s4 := (ds_postflush_full hr0 hmid).1

end Zlib.Proof
