import Zlib.Proof.Deflate.Blocks.EmitK

/-!
# Literal emission after one `INSERT_STRING` at `strstart` (`Zlib.Proof.DeflateBlocksEmitIns`)

Variants of the `DeflateBlocksEmitK` lemmas for `deflate_fast` (and `deflate_slow`) where, besides the
emission, `INSERT_STRING(s, strstart, hash_head)` ran with `insert = 0`: `head[h] = strstart`,
`prev[strstart % w_size] = old head[h]`, and `ins_h` changed to a value `< hash_size`; then
`strstart += k` (`k ≥ 1`). The hash chain is rebuilt with `validPrevChain_add` /
`validPrevChain_insert_step` (bound `strstart + 1`, one pending insert).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem deflateStateRestExtra_emitIns {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    {look ss ml1 k : Nat} {lvl : Int}
    (h : DeflateStateRestExtra tags m1 dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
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
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1) (hml3 : ml1 ≤ 2)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateRestExtra tags m2 dw := by
  rcases h with ⟨⟨hbi, hgz, hmatch⟩, hstrict, _⟩
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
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

theorem deflateStateInvCore_emitIns {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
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
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (_hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1) (hml3 : ml1 ≤ 2)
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
    (hlc : lc < 256)
    (hrv : ∀ (off : Nat), 2504 ≤ off → off + 8 ≤ 5900 → ∀ (ty : CTy), sizeofTy tags ty ≤ 8 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hrvt : ∀ i < 573, i ≠ lc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16))
    (hrvd : ∀ i < 573,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16))
    (hfo : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * lc)) (.int .u16) = some (.int .u16 v))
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
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  have hR16 : ∀ off, 2504 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u16) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hR8 : ∀ off, 2504 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u8) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u8) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRi : ∀ off, 2504 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .i32) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .i32) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRp : ∀ off t, 2504 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.ptr t) =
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
    fun i hi' => by rw [hR16 _ (by omega) (by omega), hR16 _ (by omega) (by omega)]; exact hdt i hi',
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
      exact ⟨p1, ml1, p3, p4, p5 + k, p6, p7 - k, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, hml2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        hss2, (hn "match_start" (by decide)).trans q6, hlk2, (hn "prev_length" (by decide)).trans q8,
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
theorem deflateStateInv_emitIns {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k ml1 : Nat} {lvl : Int}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hcore : DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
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
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1) (hml3 : ml1 ≤ 2)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw :=
  ⟨hcore, deflateStateRestExtra_emitIns hinv.2 hrf hk1 hA2l hins0 hnew_hd hss16 hHB hoth_hd hml1 hml2 hml3 hlk1 hlk2 hss1 hss2 hma hlvl hlvl0 hlf⟩

end Zlib.Proof
