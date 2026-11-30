import Zlib.Proof.Deflate.Blocks.EmitIns
import Zlib.Proof.Deflate.Blocks.EmitStepI
import Zlib.Proof.Deflate.Blocks.Fast.Match
import Zlib.Proof.Deflate.Blocks.Rle.DistGlue

/-!
# Match emission after one `INSERT_STRING` (`Zlib.Proof.DeflateBlocksFastMatchGlue`)

Combined invariant lemmas for `deflate_fast`'s match arm (no-insert-loop path): one insert at the old
`strstart`, the `_tr_tally_dist` symbol (`dyn_ltree` and `dyn_dtree` bumps), advance by `k = match_length`,
`match_length := ml2 ≤ 2` (0 on this path), `match_start` and `ins_h` changed.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem deflateStateRestExtra_emitInsD {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    {look ss ml1 k : Nat} {lvl : Int}
    (h : DeflateStateRestExtra tags m1 dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    {hix : Nat} (hk1 : 1 ≤ k) (hA2l : 3 ≤ look)
    (hins0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (hnew_hd : Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 ss))) (hss16 : ss < 65536)
    {HB : Nat} (hHB : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → 2 * hs ≤ HB)
    (hoth_hd : ∀ i, i ≠ hix → 2 * i + 2 ≤ HB → Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml3 : ml2 ≤ 2)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateRestExtra tags m2 dw := by
  rcases h with ⟨⟨hbi, hgz, hmatch⟩, hstrict, _⟩
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro st bv h1 h2
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2
    exact hbi st bv h1 h2
  · intro hz st h1
    rw [hrf "gzhead" (by decide)] at hz; rw [hi "status" (by decide)] at h1
    exact hgz hz st h1
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hml2] at f1; rw [hlk2] at f3; rw [hss2] at f8
    rw [hi "match_available" (by decide)] at f2; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "insert" (by decide)] at f9
    have e1 := Option.some.inj f1; have e2 := Option.some.inj (hma.symm.trans f2)
    have e3 := Option.some.inj f3
    subst e1 e2 e3
    refine ⟨fun h3 => absurd h3 (by omega), fun h1' => absurd h1' (by decide), fun h3 => ?_⟩
    exact (hmatch ml1 0 look lv sg lf bs ss ins hml1 hma hlk1 f4 f5 f6 f7 hss1 f9).2.2 (by omega)
  · intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hss2] at f5
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "insert" (by decide)] at f6
    have e5 := Option.some.inj f5; subst e5
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    obtain ⟨hh1, _⟩ := hstrict.1 lvl mt hs ws ss ins f1 f2 f3 f4 hss1 f6
    have ei := Option.some.inj (hins0.symm.trans f6); subst ei
    refine ⟨fun ho i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    by_cases hih : i = hix
    · subst hih
      refine ⟨BitVec.ofNat 16 ss, hnew_hd, Or.inr ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]; omega
    · obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi'
      exact ⟨hv, by rw [hoth_hd i hih (by have := hHB _ f3; omega)]; exact hrv, by omega⟩
  · exact dbA2_hz_ins hstrict.2 (fun fld hm => hrf fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> decide))
      (fun lv h => by have := Option.some.inj (hlvl.symm.trans h); omega) hss1 hlk1 hss2 hlk2 (by omega)
      hnew_hd (by omega) hHB hoth_hd
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩

theorem deflateStateInvCore_emitInsD {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k sn se lc ml1 : Nat} {lvl : Int}
    (hc : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw)
    (hstr : DeflateStrictHeadExtra tags m1 dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprvB : ∀ pblk, m1.blocks dw.prevBid = some pblk → ∃ pblk', m2.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhdB : ∀ hblk, m1.blocks dw.headBid = some hblk → ∃ hblk', m2.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (hpnp2 : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      NonPtrBytes m2 dw.prevBid (2 * ws))
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (_hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml3 : ml2 ≤ 2)
    {ms2 : Nat} (hms2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_start" = some ms2)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hsn1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hse : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hsn3 : sn + 3 ≤ se) (hk : k ≤ look)
    (hdiff : ∀ bks, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + k : Nat) : Int) - bks ≤ 2 ^ 30)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hpend0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hpb2 : ∀ pblk, m1.blocks dw.pbufBid = some pblk → ∃ pblk', m2.blocks dw.pbufBid = some pblk' ∧
      pblk'.kind = pblk.kind ∧ pblk'.perm = pblk.perm ∧ pblk'.size = pblk.size ∧ pblk'.align = pblk.align ∧
      ∀ lb, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lb →
        ∀ j < sn + 3, ∃ u : UInt8, pblk'.bytes (lb + j) = .byte u)
    (hlc : lc < 573)
    (hrv : ∀ (off : Nat), 2748 ≤ off → off + 8 ≤ 5900 → ∀ (ty : CTy), sizeofTy tags ty ≤ 8 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hrvt : ∀ i < 573, i ≠ lc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16))
    (hrvd : ∀ i < 573,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16))
    (hfo : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * lc)) (.int .u16) = some (.int .u16 v))
    {dc : Nat} (hdc : dc < 61)
    (hrvtD : ∀ i < 61, i ≠ dc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16))
    (hrvdD : ∀ i < 61,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16))
    (hfoD : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * dc)) (.int .u16) = some (.int .u16 v))
    (hsym2 : DeflateSymTreeInv tags m2 dw)
    {hix ih' : Nat} {oldHv : BitVec 16} (hk1 : 1 ≤ k)
    (hins0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (hhs : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → hix < hs ∧ ih' < hs)
    (hih2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih')
    (hold_rd : Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) = some (.int .u16 oldHv))
    (hnew_hd : Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 ss)))
    {HB : Nat} (hHB : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → 2 * hs ≤ HB)
    (hoth_hd : ∀ i, i ≠ hix → 2 * i + 2 ≤ HB → Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hpv : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      Sem.readVal tags m2 dw.prevBid (Int64.ofNat (2 * (ss % ws))) (.int .u16) = some (.int .u16 oldHv) ∧
      ∀ j < ws, j ≠ ss % ws → Sem.readVal tags m2 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16)) :
    DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw := by
  -- `strstart < 2 * w_size ≤ 65536`
  have hssb : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      ss < 2 * ws ∧ ss < 65536 ∧ 0 < ws := by
    intro ws hws
    rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws', _, wz, _, r2, _, r4, b1, b2, b3, _, b5, _, _, _, _, _, _, _, hpos⟩
    have e := Option.some.inj (r2.symm.trans hws); subst e
    rcases hpos with ⟨_, _, _, _, p5, _, p7, _, _, _, _, _, _, _, _, _,
        _, _, _, _, q5, _, q7, _, _, _, _, _, _, _, _, _, c2, _⟩
    have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
    have e7 : p7 = look := Option.some.inj (q7.symm.trans hlk1)
    subst e5 e7
    have hpw : 2 ^ wb ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) b2
    have hp0 : 0 < 2 ^ wb := Nat.two_pow_pos _
    omega
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  have hR16 : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u16) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hR8 : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u8) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u8) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRi : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .i32) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .i32) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRp : ∀ off t, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.ptr t) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.ptr t) :=
    fun off t h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_ptr]; decide)
  rcases hc with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, _⟩
  refine ⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_,
    fun i hi' => by rw [hR16 _ (by omega) (by omega), hR16 _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hR16 _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hR8 _ (by omega) (by omega)]; exact hdep i hi',
    ?_, hsym2⟩
  · rcases hsc with ⟨a1, a2, a3, a4, a5, r1, r2, e1, r3, r4, l1, l2, r5, l3, l4⟩
    exact ⟨a1, a2, a3, a4, a5, (hn "gzindex" (by decide)).trans r1, (hn "method" (by decide)).trans r2, e1,
      (hi "last_flush" (by decide)).trans r3, (hi "level" (by decide)).trans r4, l1, l2,
      (hi "strategy" (by decide)).trans r5, l3, l4⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, hwh, r6, hpb, hpba, hpnp, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz,
      (hn "w_bits" (by decide)).trans r1, (hn "w_size" (by decide)).trans r2,
      (hn "w_mask" (by decide)).trans r3, (hn "window_size" (by decide)).trans r4,
      b1, b2, b3, b4, b5, (hrf "window" (by decide)).trans r5, hwh.congr_blocks hwin,
      (hrf "prev" (by decide)).trans r6, ?_, ?_, hpnp2 ws r2, ?_, ?_⟩
    · obtain ⟨pb, hpb1, hpk, hpp, hpsz, hpal⟩ := hpb
      obtain ⟨pb', hpb2', hme⟩ := hprvB pb hpb1
      exact ⟨pb', hpb2', hme.2.2.2.1.trans hpk, hme.2.2.1.trans hpp, by rw [hme.1]; exact hpsz,
        by rw [hme.2.1]; exact hpal⟩
    · intro pb' hpb'
      obtain ⟨pb, hpb1, _⟩ := hpb
      obtain ⟨pb2, hpb2', hme⟩ := hprvB pb hpb1
      rw [hpb2', Option.some.injEq] at hpb'; subst hpb'
      rw [hme.2.2.2.2]; exact hpba pb hpb1
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, k1, k2, k3, k4, k5, hrd⟩
      obtain ⟨hblk', hmb', hme⟩ := hhdB hblk hmb
      obtain ⟨hlt1, hlt2⟩ := hhs hs f3
      obtain ⟨hss2w, hss16, _⟩ := hssb ws r2
      refine ⟨ih', hb, hs, hm, hsh, hblk', hih2, (hn "hash_bits" (by decide)).trans f2,
        (hn "hash_size" (by decide)).trans f3, (hn "hash_mask" (by decide)).trans f4,
        (hn "hash_shift" (by decide)).trans f5,
        g1, g2, g3, g4, g5, g6, hlt2,
        (hrf "head" (by decide)).trans f6, hmb', hme.2.2.2.1.trans k1, hme.2.2.1.trans k2,
        by rw [hme.1]; exact k3, by rw [hme.2.1]; exact k4, by rw [hme.2.2.2.2]; exact k5, fun i hi' => ?_⟩
      by_cases hih : i = hix
      · subst hih
        refine ⟨BitVec.ofNat 16 ss, hnew_hd, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]; exact hss2w
      · obtain ⟨hv, hrv, hlt⟩ := hrd i hi'
        exact ⟨hv, by rw [hoth_hd i hih (by have := hHB _ f3; omega)]; exact hrv, hlt⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
      have e7 : p7 = look := Option.some.inj (q7.symm.trans hlk1)
      subst e5 e7
      have hd := hdiff p1 q1
      exact ⟨p1, ml2, p3, p4, p5 + k, ms2, p7 - k, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, hml2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        hss2, hms2, hlk2, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        by omega, by omega, c3, by omega, by omega, by push_cast at hd ⊢; omega, c7,
        fun h => by have := c8 h; omega, c9, by omega, c11,
        fun h => absurd h.2 (by omega), hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn0, se0, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, pb2, pb3, pb4, pb5, _, _⟩
    have epd : pend = 0 := Option.some.inj (r5.symm.trans hpend0)
    have esn : sn0 = sn := Option.some.inj (r7.symm.trans hsn1)
    have ese : se0 = se := Option.some.inj (r8.symm.trans hse)
    subst epd esn ese
    obtain ⟨pblk', hpb', ek, ep, esz, eal, hby⟩ := hpb2 pblk hmpb
    exact ⟨lb, pbs, poo, 0, sn0 + 3, se0, ol, sl, mt, bb, bv, bu, pblk',
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      hsn2, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      (hn "matches" (by decide)).trans r11, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, by omega, k6, k7, k8, k9, k10, k11, k12, hpb', ek.trans pb2, ep.trans pb3,
      by rw [esz]; exact pb4, by rw [eal]; exact pb5, fun j hj => absurd hj (by omega), hby lb r1⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hRp 2904 _ (by omega) (by omega)).trans d1, (hRp 2920 _ (by omega) (by omega)).trans d2,
      (hRp 2928 _ (by omega) (by omega)).trans d3, (hRp 2944 _ (by omega) (by omega)).trans d4,
      (hRp 2952 _ (by omega) (by omega)).trans d5, (hRp 2968 _ (by omega) (by omega)).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hRi 2912 (by omega) (by omega)).trans v1, (hRi 2936 (by omega) (by omega)).trans v2,
      (hRi 2960 (by omega) (by omega)).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro i hi'
    obtain ⟨fc, dl, h1, h2⟩ := hlt i hi'
    by_cases hil : i = lc
    · subst hil
      obtain ⟨v, hv⟩ := hfo
      exact ⟨v, dl, hv, by rw [hrvd i hi']; exact h2⟩
    · exact ⟨fc, dl, by rw [hrvt i hi' hil]; exact h1, by rw [hrvd i hi']; exact h2⟩
  · intro i hi'
    obtain ⟨fc, dl, h1, h2⟩ := hdt i hi'
    by_cases hil : i = dc
    · subst hil
      obtain ⟨v, hv⟩ := hfoD
      exact ⟨v, dl, hv, by rw [hrvdD i hi']; exact h2⟩
    · exact ⟨fc, dl, by rw [hrvtD i hi' hil]; exact h1, by rw [hrvdD i hi']; exact h2⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hss2] at f6; rw [hn "insert" (by decide)] at f7
    have e6 := Option.some.inj f6; subst e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    obtain ⟨c2, _⟩ := hchain lvl mt ws hs ss ins f1 f2 f4 f5 hss1 f7
    obtain ⟨hh1, _⟩ := hstr.1 lvl mt hs ws ss ins f1 f2 f5 f4 hss1 f7
    have ei := Option.some.inj (hins0.symm.trans f7); subst ei
    refine ⟨fun ho => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hss2w, hss16, hwpos⟩ := hssb ws f4
    obtain ⟨hlt1, _⟩ := hhs hs f5
    obtain ⟨hnew_pv, hoth_pv⟩ := hpv ws f4
    have v1 := validPrevChain_add 1 (c2 ho) (fun i hi' hv hrv' => by
      obtain ⟨hv', hrv'', hlt'⟩ := hh1 ho i hi'
      rw [hrv''] at hrv'
      simp only [Option.some.injEq] at hrv'
      have := eq_of_heq (Val.int.inj hrv').2
      subst this
      omega)
    obtain ⟨v2, hs2⟩ := validPrevChain_insert_step (str := ss) (ins := 1) hlt1 hwpos rfl (Nat.le_refl 1) hss16
      hold_rd hnew_hd (fun i hi0 hne => hoth_hd i hne (by have := hHB _ f5; omega)) hnew_pv hoth_pv v1
      (fun i hi' => by
        obtain ⟨hv', hrv'', hlt'⟩ := hh1 ho i hi'
        exact ⟨hv', hrv'', by omega⟩)
    have v3 := validPrevChain_add (k - 1) v2 (fun i hi' hv hrv' => by
      obtain ⟨hv', hrv'', hlt'⟩ := hs2 i hi'
      rw [hrv''] at hrv'
      simp only [Option.some.injEq] at hrv'
      have := eq_of_heq (Val.int.inj hrv').2
      subst this
      omega)
    rw [show ss + 1 + (k - 1) = ss + k by omega] at v3
    exact v3

/-- Full `DeflateStateInv` after an emission step. -/
theorem deflateStateInv_emitInsD {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k ml1 : Nat} {lvl : Int}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hcore : DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    {hix : Nat} (hk1 : 1 ≤ k) (hA2l : 3 ≤ look)
    (hins0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (hnew_hd : Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 ss))) (hss16 : ss < 65536)
    {HB : Nat} (hHB : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → 2 * hs ≤ HB)
    (hoth_hd : ∀ i, i ≠ hix → 2 * i + 2 ≤ HB → Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml3 : ml2 ≤ 2)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw :=
  ⟨hcore, deflateStateRestExtra_emitInsD hinv.2 hrf hk1 hA2l hins0 hnew_hd hss16 hHB hoth_hd hml1 hml2 hml3 hlk1 hlk2 hss1 hss2 hma hlvl hlvl0 hlf⟩


theorem emit_step_and_pre2ID {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m2 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {look ss k sn se : Nat}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (heff : ∀ (sb : BlockId) (soff : Int64) (dw : DeflateWitness), dw.stBid = stBid →
      DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      LocalEffect m1 m2 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) (fun _ => False) (fun _ => False))
    (hinv2 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld)
    (hlk1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + k))
    (hsn1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hse : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_end" = some se)
    (hk1 : 1 ≤ k) (hk2 : k ≤ look) (hk3 : k ≤ 258) :
    DeflateBlockStep prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] m2 ∧
    dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush] ∧
    (sn + 6 ≤ se → DeflateFastPre2 prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush]) := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrm
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  have hinvM2 := hinv2 sb soff dw rfl hinv
  have heff' := heff sb soff dw rfl hinv
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hunch : ∀ b, (m1.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.pbufBid → b ≠ dw.headBid →
      b ≠ dw.prevBid → m2.blocks b = m1.blocks b := fun b hs h1 h2 h3 h4 =>
    heff'.2.2.1 b hs (touchesBlock_nil _) (by rintro (e | e | e | e) <;> contradiction) id
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb2 : m2.blocks sb = m1.blocks sb := hunch sb (by simp [hsblk]) hsb'.1 hsb'.2.2.2.2 hsb'.2.2.2.1 hsb'.2.2.1
  have hzs : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb2
  have hzsN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsb2
  have hzsI : ∀ fld, readIntField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsb2
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  have hS : ∀ b, (b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h | h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have hfpS := LocalEffect.to_framePreserved heff' (allowed := fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
    (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id)
  have hfpS' : FramePreserved m1 m2 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) :=
    ⟨fun b hs hna => hfpS.1 b hs (fun h => hna (hS b h)),
     fun b blk h0 h1 hna => hfpS.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  refine ⟨⟨hlib2, flush, sb, soff, dw, nI, nI, nO, nO, aI, aI, aO, aO, rfl, hinv, hinvM2,
    fun h => h.congr_block hsb2, hzs "msg", r_ni, r_ai, r_no, r_ao,
    (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no, (hzsN _).trans r_ao,
    Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), Or.inl (Or.inl ?_), fun fld hm => hrf fld ?_,
    PreservesOutsideRange.of_blocks_eq hsb2, ?_, localEffect_tighten_gen heff' hfpS'⟩, ?_⟩
  · unfold deflateEmitTuple
    simp only [hn "match_available" (by decide), hi "level" (by decide),
      hlk1, hlk2, hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨heff'.1, fun b blk hb hk => ?_⟩
    have hnst : b ≠ dw.stBid := by
      rintro rfl; obtain ⟨s0, hs0, hk0, _⟩ := hinv.1.2.1; rw [hs0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have hnpb : b ≠ dw.pbufBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have hnhd : b ≠ dw.headBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have hnpv : b ≠ dw.prevBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have := hunch b (by simp [hb]) hnst hnpb hnhd hnpv
    exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  -- `DeflateFastPre2` at `m2`
  have hwr2 : aO = 0 ∨ Writable m2 nO aO := by
    rcases hwr with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩
    · exact Or.inl h0
    rcases hdisj with h0 | hdisj
    · exact Or.inl h0
    subst hnOeq
    have hob_n := hdisj ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    have hob2 : m2.blocks ob = m1.blocks ob := hunch ob (by simp [hob]) hob_n.1.1 hob_n.1.2.2.2.2 hob_n.1.2.2.2.1 hob_n.1.2.2.1
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩
  have hFP : dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr dw.stBid 0, .int .i32 flush] := by
    refine ⟨⟨hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinvM2,
        ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
        hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, hwr2, hdisj, ?_⟩,
      .ptr dw.stBid 0, flush, lvl, rfl, (hi "level" (by decide)).trans hlvl, hlvl0,
      (hi "match_available" (by decide)).trans hma⟩
    · obtain ⟨st, h1, h2⟩ := hstatus
      exact ⟨st, (hi "status" (by decide)).trans h1, h2⟩
    · obtain ⟨t, ht⟩ := hti; exact ⟨t, (hzsN _).trans ht⟩
    · obtain ⟨t, ht⟩ := hto; exact ⟨t, (hzsN _).trans ht⟩
    · rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
      · exact Or.inl ⟨l, (hi "level" (by decide)).trans hl, hl0⟩
      · exact Or.inr ⟨dt, (hzsI _).trans hdt⟩
    · rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, hpi, hib, hiin, hiby⟩, hdI, hne⟩
      · exact Or.inl h0
      · subst hpi
        have hib_n := hdI ib rfl
        simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hib_n
        have hib2 : m2.blocks ib = m1.blocks ib := hunch ib (by simp [hib]) hib_n.1.1 hib_n.1.2.2.2.2 hib_n.1.2.2.2.1 hib_n.1.2.2.1
        exact Or.inr ⟨⟨ib, ioff, iblk, rfl, hib2.trans hib, hiin, hiby⟩, hdI, hne⟩
  refine ⟨hFP, fun hnoflush => ⟨hFP, dw.stBid, flush, rfl, ?_⟩⟩
  · obtain ⟨⟨lf, hlf, hlf2⟩, _, hx3, hx4, hx5⟩ := hx
    refine ⟨⟨lf, (hi "last_flush" (by decide)).trans hlf, hlf2⟩, fun sn' se' h1 h2 => ?_,
      fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv ((hi "bi_valid" (by decide)).symm.trans hb),
      dbA2_loopX_emit hx5 (fun fld hm => hrf fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) hsn1 hsn2 hss1 hss2 hk1 hma hstatus⟩
    · rw [hsn2] at h1; rw [hn "sym_end" (by decide)] at h2
      have := Option.some.inj h1; have := Option.some.inj (hse.symm.trans h2); omega
    · rw [hss2] at h1; rw [hi "block_start" (by decide)] at h2; rw [hsn2] at h3
      rw [hn "sym_end" (by decide)] at h4
      have e1 := Option.some.inj h1; have e3 := Option.some.inj h3
      have e4 := Option.some.inj (hse.symm.trans h4)
      subst e1 e3 e4
      obtain ⟨ma, hm, hm0, hm1, this⟩ := hx3 ss bs sn se hss1 h2 hsn1 hse
      refine ⟨ma, (hi "match_available" (by decide)).trans hm, hm0, hm1, ?_⟩
      push_cast
      omega


/-- Bytes of the state block touched between the post-insert memory and the end of the no-insert path. -/
def GlueMod (lc dc : Nat) (i : Nat) : Prop :=
  (128 ≤ i ∧ i < 132) ∨ (160 ≤ i ∧ i < 164) ∨ (172 ≤ i ∧ i < 184) ∨ (5900 ≤ i ∧ i < 5904) ∨
    (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨ (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)

theorem glue_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
        "match_start"] : List String)) ||
      decide (f.off + f.sz ≤ 128) || (decide (132 ≤ f.off) && decide (f.off + f.sz ≤ 160)) ||
      (decide (164 ≤ f.off) && decide (f.off + f.sz ≤ 172)) ||
      (decide (184 ≤ f.off) && decide (f.off + f.sz ≤ 212)) ||
      (decide (2748 ≤ f.off) && decide (f.off + f.sz ≤ 5900)) || decide (5904 ≤ f.off)) = true := by
  decide

theorem glue_field_untouched {fld : String} {lc dc : Nat} (hlc : lc < 573) (hdc : dc < 61)
    (hnf : fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
      "match_start"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ GlueMod lc dc (fd.off + j) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp glue_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold GlueMod at hmod
  rcases this with ((((((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
  · exact hnf h
  all_goals omega

theorem insml_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["ins_h", "match_length", "match_start"] : List String)) ||
      decide (f.off + f.sz ≤ 128) || (decide (132 ≤ f.off) && decide (f.off + f.sz ≤ 160)) ||
      (decide (164 ≤ f.off) && decide (f.off + f.sz ≤ 176)) || decide (180 ≤ f.off)) = true := by
  decide

theorem insml_field_untouched {fld : String} (hnf : fld ∉ (["ins_h", "match_length", "match_start"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz,
      ¬ ((160 ≤ fd.off + j ∧ fd.off + j < 164) ∨ (176 ≤ fd.off + j ∧ fd.off + j < 180)) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp insml_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with (((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h
  · exact hnf h
  all_goals omega

theorem dist_code_nonneg_lt_fg (i : Nat) (hi : i < 512) :
    0 ≤ Zlib.Tables.treesH_vals__dist_code[i]! ∧ Zlib.Tables.treesH_vals__dist_code[i]! < 30 := by
  have hall : (List.range 512).all (fun k =>
      decide (0 ≤ Zlib.Tables.treesH_vals__dist_code[k]! ∧ Zlib.Tables.treesH_vals__dist_code[k]! < 30)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem fdDCode_eq {d : Nat} (hd1 : 1 ≤ d) (hd : d ≤ 32768) :
    Zlib.Tables.treesH_vals__dist_code[if (UInt8.ofNat (d % 256)).toNat + 256 * (UInt8.ofNat (d / 256)).toNat - 1 < 256
      then (UInt8.ofNat (d % 256)).toNat + 256 * (UInt8.ofNat (d / 256)).toNat - 1
      else 256 + ((UInt8.ofNat (d % 256)).toNat + 256 * (UInt8.ofNat (d / 256)).toNat - 1) / 128]!.toNat =
      fdDCode d ∧ (UInt8.ofNat (d % 256)).toNat + 256 * (UInt8.ofNat (d / 256)).toNat = d := by
  have e0 : (UInt8.ofNat (d % 256)).toNat = d % 256 := uint8_ofNat_toNat_bl (Nat.mod_lt _ (by decide))
  have e1 : (UInt8.ofNat (d / 256)).toNat = d / 256 := uint8_ofNat_toNat_bl (by omega)
  have ed : d % 256 + 256 * (d / 256) = d := by omega
  rw [e0, e1, ed]
  refine ⟨?_, rfl⟩
  unfold fdDCode fdDIdx
  have hidx : (if d - 1 < 256 then d - 1 else 256 + (d - 1) / 128) < 512 := by split <;> omega
  obtain ⟨h0, h30⟩ := dist_code_nonneg_lt_fg _ hidx
  rw [BitVec.toNat_ofInt, show ((2 ^ 8 : Nat) : Int) = 256 from rfl, Int.emod_eq_of_lt h0 (by omega)]

theorem fastNoInsGlue_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : FastNoInsGlue prog gEnv m0 os0 := by
  intro s0 n r m4 m6 m8 m10 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv H hm8 hpre8 hhm8 hbm810
    hrd10 hH
  obtain ⟨⟨⟨rI, m, flush, look0, oldHv, m3, hctx, hrE, hlook0, hbm34⟩, hA⟩, hMid, hbfv_prop, _, hbm68, hss8, hml8⟩ :=
    hpre8
  subst look0
  obtain ⟨hs_r4, _, _, _, _, rml4, rss4, rms4, rlk4, _, rsn4, rse4, hroom4, h3, h258, hmllk, hms1, hdist, hssml,
    hne4, _, hpbB4, hsym4, hrdL4, hL, hrdD4, hD⟩ := hA
  obtain ⟨m5, htbm45, hsn5, hrdL5, hrdD5, hbytes5, hbm56, hlk6⟩ := hMid
  obtain ⟨hl1, hl2, _, _, hmid, hhh, hlkC, h3C, hssC, hpost⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨lookM, hlk, hlk1⟩, hmeas, _, htyM, hgM⟩ :=
    id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlk hmeas
  have elkM : lookM = look := Option.some.inj (hlk.symm.trans hlkC)
  subst lookM
  have hs_r : rI.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst lkS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, rsym, r7, r8, _, _, _, _, _, _, k1, k2, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have ess : ssS = ss := Option.some.inj (q5.symm.trans hssC)
  subst ess
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
    have := (hinv.2.1.2.2 mlS maS look levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 h3C
    rw [← this]; exact q13
  have hpostK := hpost
  -- the insertion frame `m → m3`
  obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
    hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, _,
    _, _, r6', hpbR, _, hpnp, hhash, _⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
  subst hblkS
  have ewm : wmask = wm := Option.some.inj (rwm.symm.trans hwm)
  have ehm : hmS = hm := Option.some.inj (f4.symm.trans hhm)
  subst ewm ehm
  obtain ⟨pblkR, hpbR', _, _, hpszR, _⟩ := hpbR
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hfr : FastInsFrame m m3 dw := by
    refine ⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨sA, hsA, hmA, _⟩ := hfr.2 sblk0 hsb0
  -- `m4` values equal the `m` values
  have hun4 : ∀ fld, fld ∉ (["ins_h", "match_length", "match_start"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    have hfi : fld ≠ "ins_h" := fun e => hf (by rw [e]; decide)
    unfold readNatField?
    rw [hbm34.readField?_unchanged hok hcs hsA (insml_field_untouched hf),
      hfr.readField?_st hok hcs hsb0 (fif_field_untouched hfi)]
  have esn : snS = sn := Option.some.inj (r7.symm.trans ((hun4 _ (by decide)).symm.trans rsn4))
  have ese : seS = se := Option.some.inj (r8.symm.trans ((hun4 _ (by decide)).symm.trans rse4))
  subst esn ese
  have hpb3 : m3.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    hfr.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)
  have hsymm : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat lbS)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf rsym
  have hsym4' := hsym4
  rw [show (5888 : Int64) = Int64.ofNat 5888 from rfl] at hsym4' hsymm
  rw [hbm34.readVal_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_ptr] at hj; omega),
    hfr.readVal_st hsb0 (by omega) (fun j hj hP => by rw [sizeofTy_ptr] at hj; omega), hsymm] at hsym4'
  simp only [Option.some.injEq, Val.ptr.injEq] at hsym4'
  obtain ⟨epbuf, elb⟩ := hsym4'
  subst epbuf
  have elb' : lbS = litBuf := by
    obtain ⟨_, _, _, _, _, hlim4⟩ := hpbB4
    have := congrArg Int64.toInt elb
    rw [TreesBuild.int64_ofNat_toInt _ (by omega), TreesBuild.int64_ofNat_toInt _ (by omega)] at this
    exact_mod_cast this
  subst elb'
  -- blocks along the chain
  obtain ⟨s4, hs4, _, _⟩ := hbm34.blkRel sA hsA
  obtain ⟨s5, hs5, _, _⟩ := htbm45.blk1Rel s4 hs4
  obtain ⟨s6, hs6, _, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s8, hs8, _, _⟩ := hbm68.blkRel s6 hs6
  obtain ⟨s10, hs10, _, _⟩ := hbm810.blkRel s8 hs8
  obtain ⟨hlidx_eq, hlidx⟩ := rlLIdx_eq h3 h258
  have hlc573 : rlLIdx ml < 573 := by omega
  have hd1 : 1 ≤ ssS - ms := by omega
  have hdc30 : fdDCode (ssS - ms) < 30 := fdDCode_lt h hd1 hdist
  have hdc61 : fdDCode (ssS - ms) < 61 := by omega
  -- the composed footprint `m3 → m10`
  have T := (((TwoBlkMut.of_blkMut1 hne hbm34).trans htbm45).trans (TwoBlkMut.of_blkMut1 hne hbm56)).trans
    ((TwoBlkMut.of_blkMut1 hne hbm68).trans (TwoBlkMut.of_blkMut1 hne hbm810))
  have Tt : TwoBlkMut m3 m10 dw.stBid dw.pbufBid (GlueMod (rlLIdx ml) (fdDCode (ssS - ms)))
      (fun i => lbS + snS ≤ i ∧ i < lbS + snS + 3) :=
    T.mono (fun i hi => by unfold GlueMod; omega) (fun i hi => by simp only [or_false, false_or] at hi; exact hi)
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ GlueMod (rlLIdx ml) (fdDCode (ssS - ms)) (off + j)) →
      Sem.readVal prog.tags m10 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => (Tt.readVal1_nat_unchanged hsA hlt hd).trans
      (hfr.readVal_st hsb0 hlt (fun j hj hP => hd j hj (Or.inl hP)))
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
      "match_start"] : List String) →
      readField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    have hins : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    exact (Tt.readField?1_unchanged hok hcs hsA
      (fun fd hmem hname j hj => glue_field_untouched hlc573 hdc61 hnf fd hmem hname j hj)).trans
      (hfr.readField?_st hok hcs hsb0 (fif_field_untouched hins))
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
      "match_start"] : List String) →
      readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hiE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
      "match_start"] : List String) →
      readIntField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfE fld hf]
  -- the changed fields at `m10`
  have hml10 : readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "match_length" = some 0 := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "match_length")
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ (by decide)
    rw [hbm810.readVal_nat_unchanged (off := 160) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hml8
  have hss10 : readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + ml) := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "strstart")
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ hssml
    rw [hbm810.readVal_nat_unchanged (off := 172) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hss8
  have hlk10 : readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - ml) := by
    have hlk32 : look < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk).1
    refine readNatField?_of_readVal_u32_bl hok (fld := "lookahead")
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ (by omega)
    rw [hbm810.readVal_nat_unchanged (off := 180) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm68.readVal_nat_unchanged (off := 180) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hlk6
  have hsn10 : readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) := by
    have hsn32 : snS + 3 < 2 ^ 32 := by omega
    refine readNatField?_of_readVal_u32_bl hok fd_sym_next rfl ?_ hsn32
    show Sem.readVal prog.tags m10 dw.stBid (Int64.ofNat 5900) (.int .u32) = _
    rw [hbm810.readVal_nat_unchanged (off := 5900) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm68.readVal_nat_unchanged (off := 5900) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 5900) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn5
  have hms10 : readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "match_start" = some ms := by
    obtain ⟨hms32, hms_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl rms4
    refine readNatField?_of_readVal_u32_bl hok (fld := "match_start")
      (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ hms32
    rw [hbm810.readVal_nat_unchanged (off := 176) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm68.readVal_nat_unchanged (off := 176) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 176) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm45.readVal1_nat_unchanged (off := 176) hs4 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa [Sem.readVal, CTy.unqual] using hms_t
  have hH32 : H.toNat < 2 ^ 32 := H.isLt
  have hih10 : readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "ins_h" = some H.toNat :=
    readNatField?_of_readVal_u32_bl hok (fld := "ins_h") (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl (by rw [hrd10, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hH32
  have hhm10 : readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "hash_mask" = some hm8 := by
    unfold readNatField?
    rw [hbm810.readField?_unchanged hok hcs hs8 (fif_field_untouched (by decide))]
    exact hhm8
  have ehm8 : hm8 = hmS := Option.some.inj (hhm10.symm.trans ((hnE _ (by decide)).trans hhm))
  subst ehm8
  -- tree slots at `m10`
  have hlslot10 : Sem.readVal prog.tags m10 dw.stBid (Int64.ofNat (212 + 4 * rlLIdx ml)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) := by
    rw [hbm810.readVal_nat_unchanged (off := (212 + 4 * rlLIdx ml)) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm68.readVal_nat_unchanged (off := (212 + 4 * rlLIdx ml)) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := (212 + 4 * rlLIdx ml)) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hrdL5
  have hdslot10 : Sem.readVal prog.tags m10 dw.stBid (Int64.ofNat (2504 + 4 * fdDCode (ssS - ms))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) := by
    rw [hbm810.readVal_nat_unchanged (off := (2504 + 4 * fdDCode (ssS - ms))) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm68.readVal_nat_unchanged (off := (2504 + 4 * fdDCode (ssS - ms))) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := (2504 + 4 * fdDCode (ssS - ms))) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hrdD5
  have hlslotm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (212 + 4 * rlLIdx ml)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL)) := by
    have := hrdL4
    rw [Nat.add_zero, hbm34.readVal_nat_unchanged (off := (212 + 4 * rlLIdx ml)) hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hfr.readVal_st (off := (212 + 4 * rlLIdx ml)) hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)] at this
    exact this
  have hdslotm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (2504 + 4 * fdDCode (ssS - ms))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD)) := by
    have := hrdD4
    rw [Nat.add_zero, hbm34.readVal_nat_unchanged (off := (2504 + 4 * fdDCode (ssS - ms))) hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hfr.readVal_st (off := (2504 + 4 * fdDCode (ssS - ms))) hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)] at this
    exact this
  -- the symbol-tree invariant at `m10`
  obtain ⟨p10, hp10, hmp10, hbp10⟩ := Tt.blk2Rel pblkS (hpb3.trans pb1)
  have hb5 := hbytes5 p10 ((hbm56.otherEq _ (Ne.symm hne)).symm.trans ((hbm68.otherEq _ (Ne.symm hne)).symm.trans
    ((hbm810.otherEq _ (Ne.symm hne)).symm.trans hp10)))
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, _, _, _⟩
  rw [rlb, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [pb1, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  obtain ⟨hdcE, hdE⟩ := fdDCode_eq hd1 hdist
  have hsym2 : DeflateSymTreeInv prog.tags m10 dw := by
    refine deflateSymTreeInv_tally_dist (b0 := UInt8.ofNat ((ssS - ms) % 256)) (b1 := UInt8.ofNat ((ssS - ms) / 256))
      (b2 := UInt8.ofNat (ml - 3)) (lcode := rlLIdx ml) (dcode := fdDCode (ssS - ms)) hsym_inv rlb r7 pb1
      ((hnE _ (by decide)).trans rlb) hsn10 ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp10
      (fun j hj => hbp10 _ (by omega)) hb5.1 hb5.2.1 hb5.2.2 (by rw [hdE]; exact hd1) (by rw [hdE]; exact hdist)
      hlidx_eq hlidx hdcE hdc30
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      (fun v hv => by
        rw [hlslotm] at hv
        have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
        subst hv2
        rw [hlslot10, bv16_ofNat_succ])
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      (fun v hv => by
        rw [hdslotm] at hv
        have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
        subst hv2
        rw [hdslot10, bv16_ofNat_succ])
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
  have hst2 : HeapRwBlock m10 dw.stBid 5968 8 := by
    obtain ⟨s10', hs10', hme, _⟩ := Tt.blk1Rel sA hsA
    have hm := hmA.trans hme
    exact ⟨s10', hs10', hm.2.2.2.1.trans hk0, hm.2.2.1.trans hrw0, by rw [hm.1]; exact hsz0, by rw [hm.2.1]; exact hal0⟩
  have hsb10 : m10.blocks sb = m.blocks sb :=
    (Tt.otherEq sb hsb'.1 hsb'.2.2.2.2).trans (hfr.1 sb hsb'.1 hsb'.2.2.2.1 hsb'.2.2.1)
  -- head / prev facts at `m10`
  have hhd63 : m10.blocks dw.headBid = m3.blocks dw.headBid := Tt.otherEq _ (Ne.symm hne_sh) hnd.2.2.2.1
  have hpv63 : m10.blocks dw.prevBid = m3.blocks dw.prevBid := Tt.otherEq _ (Ne.symm hne_sp) hnd.2.2.1.2
  have hpv32 : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hmmH.2.1 _ hne_ph
  have hhd21 : m2.blocks dw.headBid = m1.blocks dw.headBid := hmmP.2.1 _ (Ne.symm hne_ph)
  have hhd10 : m1.blocks dw.headBid = m.blocks dw.headBid := hbm.otherEq _ (Ne.symm hne_sh)
  have hpv10 : m1.blocks dw.prevBid = m.blocks dw.prevBid := hbm.otherEq _ (Ne.symm hne_sp)
  have hImod : I = ssS % wsize := by
    rw [hI, wb4, wb3]
    first | exact Nat.and_two_pow_sub_one_eq_mod _ _ | exact Nat.and_pow_two_sub_one_eq_mod _ _
  have hss16 : ssS < 65536 := by
    obtain ⟨wbX, wsX, _, wzX, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbX ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    omega
  have hcore : DeflateStateInvCore prog.tags gEnv m10 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emitInsD (k := ml) (lc := rlLIdx ml) hinv.1 hinv.2.2.1 hsb10
      ((Tt.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2).trans (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1))
      (fun pblk' hp' => by
        rw [← hpv10] at hp'
        obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hp'
        exact ⟨b', by rw [hpv63, hpv32]; exact hb', hme⟩)
      (fun hblk' hh' => by
        rw [← hhd10, ← hhd21] at hh'
        obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hh'
        exact ⟨b', by rw [hhd63]; exact hb', hme⟩)
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        have h1 : NonPtrBytes m1 dw.prevBid (2 * wsize) := hpnp.congr_block hpv10
        have h2 : NonPtrBytes m2 dw.prevBid (2 * wsize) :=
          fw_nonPtr_mut (by rw [hpv10]; exact hpb)
            (by rw [hImod]; have := Nat.mod_lt ssS (show 0 < wsize by omega); omega)
            hmmP ⟨_, hrdP⟩ h1
        exact h2.congr_block (hpv63.trans hpv32))
      hst2 hrfE q2 hml10 (by decide) hms10 hlk hlk10 q5 hss10 r7 hsn10 r8 hroom hmllk
      (fun bks hb => by obtain ⟨_, hmX, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; have := Option.some.inj (hmX.symm.trans hma); push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hlc573
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold GlueMod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      ⟨_, hlslot10⟩ (dc := fdDCode (ssS - ms)) hdc61
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      ⟨_, hdslot10⟩ hsym2 (hix := W.toNat) (ih' := H.toNat) (oldHv := oldHv) (by omega) hins0
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; omega) hih10 hold
      (by rw [readVal_eq_of_blocks_eq prog.tags hhd63]; exact hrdH)
      (HB := hblk.size) (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact k3)
      (fun i hi hsz => by
        rw [readVal_eq_of_blocks_eq prog.tags hhd63, hothH i hi hsz,
          readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        refine ⟨by rw [readVal_eq_of_blocks_eq prog.tags (hpv63.trans hpv32), ← hImod]; exact hrdP, fun j hj hjne => ?_⟩
        rw [readVal_eq_of_blocks_eq prog.tags (hpv63.trans hpv32), hothP j (by rw [hImod]; exact hjne) (by omega),
          readVal_eq_of_blocks_eq prog.tags hpv10])
    rw [pb1, Option.some.injEq] at hp; subst hp
    refine ⟨p10, hp10, hmp10.2.2.2.1, hmp10.2.2.1, hmp10.1, hmp10.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans rlb)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp10 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb5.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb5.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb5.2.2⟩
  have hinv10 : DeflateStateInv prog.tags gEnv m10 (.ptr sb soff) dw :=
    deflateStateInv_emitInsD hinv hcore hrfE (hix := W.toNat) (by omega) (by omega) hins0
      (by rw [readVal_eq_of_blocks_eq prog.tags hhd63]; exact hrdH) hss16
      (HB := hblk.size) (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact k3)
      (fun i hi hsz => by
        rw [readVal_eq_of_blocks_eq prog.tags hhd63, hothH i hi hsz,
          readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      q2 hml10 (by decide) hlk hlk10 q5 hss10 hma hlvl hlvl0 hx.1
  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [pb1, Option.some.injEq] at hpbk; subst hpbk
  obtain ⟨hbk, hhbk, hhk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pvk, hpvk, hpvk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  have heff : LocalEffect m m10 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False) := by
    refine ⟨Nat.le_trans hbm.nextLe (Nat.le_trans hmmP.1 (Nat.le_trans hmmH.1 Tt.nextLe)), rfl,
      fun b _ _ hn _ => (Tt.otherEq b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inl e)))).trans
        (hfr.1 b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inr (Or.inl e))))
          (fun e => hn (Or.inr (Or.inr (Or.inr e))))), ?_, fun _ hf => False.elim hf, ?_⟩
    · rintro b blk hb (ht | e | e | e | e) _
      · exact False.elim (touchesBlock_nil b ht)
      · subst e
        obtain ⟨s1, hs1, hme1, _⟩ := hfr.2 blk hb
        obtain ⟨s2, hs2, hme2, _⟩ := Tt.blk1Rel s1 hs1
        exact ⟨s2, hs2, hme1.trans hme2, fun hn => False.elim (hn (Or.inl rfl))⟩
      · subst e
        obtain ⟨s2, hs2, hme2, _⟩ := Tt.blk2Rel blk (hpb3.trans hb)
        exact ⟨s2, hs2, hme2, fun hn => False.elim (hn (Or.inr (Or.inl rfl)))⟩
      · subst e
        rw [← hhd10, ← hhd21] at hb
        obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hb
        exact ⟨b', by rw [hhd63]; exact hb', hme, fun hn => False.elim (hn (Or.inr (Or.inr (Or.inl rfl))))⟩
      · subst e
        rw [← hpv10] at hb
        obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hb
        exact ⟨b', by rw [hpv63, hpv32]; exact hb', hme, fun hn => False.elim (hn (Or.inr (Or.inr (Or.inr rfl))))⟩
    · intro b blk hnone hsome
      have h1 : b ≠ dw.stBid := fun e => by subst e; rw [hsb0] at hnone; cases hnone
      have h2 : b ≠ dw.pbufBid := fun e => by subst e; rw [pb1] at hnone; cases hnone
      have h3 : b ≠ dw.headBid := fun e => by subst e; rw [hhbk] at hnone; cases hnone
      have h4 : b ≠ dw.prevBid := fun e => by subst e; rw [hpvk] at hnone; cases hnone
      rw [Tt.otherEq b h1 h2, hfr.1 b h1 h3 h4, hnone] at hsome; cases hsome
  have hlib10 : LibGlobalsOk prog gEnv m0 os0 m10 os := by
    refine LocalEffect.to_libGlobalsOk hlibm heff
      (fun x hm0x hne' => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => hf⟩)
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlibm.2.1.1 x blk0 hblk0 hne'
    have hinit := (hlibm.2.2.roGlobals x hm0x hne').trans hblk0
    rintro (e | e | e | e) <;> subst e
    · rw [hsb0, Option.some.injEq] at hinit; subst hinit; rw [hk0] at hro0; cases hro0.2
    · rw [pb1, Option.some.injEq] at hinit; subst hinit; rw [hpk0] at hro0; cases hro0.2
    · rw [hhbk, Option.some.injEq] at hinit; subst hinit; rw [hhk0] at hro0; cases hro0.2
    · rw [hpvk, Option.some.injEq] at hinit; subst hinit; rw [hpvk0] at hro0; cases hro0.2
  obtain ⟨hstep, hFP, hP2⟩ := emit_step_and_pre2ID (k := ml) hpre hlib10
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact heff)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv10)
    hrfE hlk hlk10 q5 hss10 r7 hsn10 r8 (by omega) hmllk h258
  have hstrm_m := hinv.1.2.2.2.2.2.2.2.1
  have hai10 : readNatField? prog.tags m10 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hsb10).trans r_ai
  have hmeasE : blockLoopMeas prog.tags { regs := rI, stack := [], mem := m, os := os } = look + aI :=
    blockLoopMeas_eq hs_r hlk hstrm_m r_ai
  subst hrE
  have hbfH : (RegEnv.set rI "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "bflush" =
      some (vbf, .int .i32) := (RegEnv.lookup_set_ne rI _ _ (by decide)).trans hbf
  have htyH : ScratchTyped fastScratch s0
      { regs := RegEnv.set rI "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy, stack := [], mem := m3,
        os := os } :=
    scratchTyped_set htyM hhh
  have hregsH : ∀ x, x ∉ fastScratch →
      (RegEnv.set rI "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup x = s0.regs.lookup x :=
    fun x hx' => (RegEnv.lookup_set_ne rI _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregs x hx')
  generalize hrH : RegEnv.set rI "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy = rH at hbfH htyH hregsH hs_r4 ⊢
  have hs_rB : (rH.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne rH _ _ (by decide)).trans hs_r4
  have hmeas10 : blockLoopMeas prog.tags
      { regs := rH.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m10, os := os } = (look - ml) + aI :=
    blockLoopMeas_eq hs_rB hlk10 ((hrfE _ (by decide)).trans hstrm_m) hai10
  have hos0 : os = s0.os := hos
  refine ⟨hos, hs0, fun x hx' => (RegEnv.lookup_set_ne rH _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregsH x hx'),
    dw.stBid, flush, bfv, hl1, hl2, RegEnv.lookup_set_eq _ hbfH, hFP,
    blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep), by omega, fun hz => hP2 ?_, fun hnz => ?_,
    scratchTyped_set htyH hbfH, fun e a c => by
      obtain ⟨hM3, hf3⟩ := dbK3_m11_ins h hinv (hgM e a c) hpostK q5 hlk h3C
      have q5' : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
        unfold readNatField? at q5 ⊢; rw [hf3 _ (by decide)]; exact q5
      have hlk' : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
        unfold readNatField? at hlk ⊢; rw [hf3 _ (by decide)]; exact hlk
      obtain ⟨s10x, hs10x, hmx, _⟩ := Tt.blk1Rel sA hsA
      exact dbK3_m11_of_frame hM3 ((hrfE "head" (by decide)).trans (hf3 "head" (by decide)).symm)
        ((hrfE "hash_size" (by decide)).trans (hf3 "hash_size" (by decide)).symm)
        (fun a1 b1 c1 d1 r1 r2 r3 r4 => by
          rw [q5', Option.some.injEq] at r1; rw [hlk', Option.some.injEq] at r2
          rw [hss10, Option.some.injEq] at r3; rw [hlk10, Option.some.injEq] at r4
          subst r1 r2 r3 r4; omega)
        ⟨ssS, look, q5', hlk'⟩
        (fun hb hh => by
          have e1 := Option.some.inj (hh.symm.trans ((hf3 "head" (by decide)).trans (dbK3_head_of_inv hinv)))
          injection e1 with e2
          subst e2
          exact hhd63)
        (fun _ _ _ => ⟨s10x, hs10x, hmx.2.2.2.1.trans (hmA.2.2.2.1.trans hk0)⟩)⟩
  · have : ¬ (snS + 3 = seS) := fun hq => (hbfv_prop.mpr hq) hz
    omega
  · refine ⟨⟨snS + 3, hsn10, by omega⟩, ?_⟩
    obtain ⟨lf, hlf1, hlf2⟩ := hx.1
    exact ⟨⟨lf, (hiE _ (by decide)).trans hlf1, hlf2⟩,
      dbA2_loopX_emit hx.2.2.2.2 (fun fld hm => hrfE fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) r7 hsn10 q5 hss10 (by omega) hma hstatusA2⟩

end Zlib.Proof
