import Zlib.Proof.Gzwrite.Comp.FlushHF
import Zlib.Proof.Gzwrite.DirExit
import Zlib.Proof.Gzwrite.InvTransferD

/-! # The pending-output loop exit and the refill (`Zlib.Proof.GzwritePendExit`)

`gzw_osLE_of_frame2`: a two-range byte frame on `gz_state` as an `OSLocalEffect`.  `gzwInv_transfer_flush`: the
relaxed write-mode invariant across a change of `x.next`, `again`, `next_out` / `avail_out` (the output window
supplied).  `gzw_cl_pendExit`: `GzwCLPendExitHyp`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzw_osLE_of_frame2 {m m' : Mem} {os : OSState} {gz e : BlockId} {l1 h1 l2 h2 : Nat}
    (hnb : m.nextBlock ≤ m'.nextBlock) (hfr : ∀ b, b ≠ gz → b ≠ e → m'.blocks b = m.blocks b)
    (hgzF : ∀ blk1, m.blocks gz = some blk1 → ∃ blk, m'.blocks gz = some blk ∧ BlockMetaEq blk1 blk ∧
      ∀ i, ¬ (l1 ≤ i ∧ i < h1) → ¬ (l2 ≤ i ∧ i < h2) → blk.bytes i = blk1.bytes i)
    (herrF : ∀ blk1, m.blocks e = some blk1 → ∃ blk, m'.blocks e = some blk ∧ BlockMetaEq blk1 blk ∧
      (BytesConcrete blk1 4 → BytesConcrete blk 4))
    (hgzS : (m.blocks gz).isSome = true) (herrS : (m.blocks e).isSome = true) (he : os.errnoBlk = e) :
    OSLocalEffect m m' os os [(gz, l1, h1), (gz, l2, h2)] (fun _ => False) (fun _ => False) (fun _ => False) := by
  subst he
  have hT : ∀ b, TouchesBlock [(gz, l1, h1), (gz, l2, h2)] b → b = gz := fun b ⟨r, hr, hrb⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact hrb.symm
  refine ⟨hnb, rfl, id, Or.inl rfl, fun b _ hnt _ _ hne _ => hfr b (fun h => hnt ⟨_, .head _, h.symm⟩) hne,
    fun b blk hb _ htm _ _ => ?_, fun eblk heb _ _ => let ⟨b, h1, h2, h3⟩ := herrF eblk heb; ⟨b, h1, h2, fun hc _ _ => h3 hc⟩, fun _ h => h.elim, fun b blk hb hn => ?_,
    fun b blk hn hs => ?_⟩
  · rcases htm with ht | h
    · have := hT b ht; subst this
      obtain ⟨blk', hb', hme, hby⟩ := hgzF blk hb
      refine ⟨blk', hb', hme, fun _ i hi => hby i (fun h => hi ⟨_, .head _, rfl, h.1, h.2⟩)
        (fun h => hi ⟨_, .tail _ (.head _), rfl, h.1, h.2⟩)⟩
    · exact h.elim
  · exfalso
    by_cases hb1 : b = gz
    · subst hb1; obtain ⟨_, hb', _⟩ := hgzF blk hb; rw [hn] at hb'; cases hb'
    by_cases hb2 : b = os.errnoBlk
    · subst hb2; obtain ⟨_, hb', _⟩ := herrF blk hb; rw [hn] at hb'; cases hb'
    · rw [hfr b hb1 hb2, hb] at hn; cases hn
  · exfalso
    by_cases hb1 : b = gz
    · subst hb1; rw [hn] at hgzS; cases hgzS
    by_cases hb2 : b = os.errnoBlk
    · subst hb2; rw [hn] at herrS; cases herrS
    · rw [hfr b hb1 hb2, hn] at hs; cases hs

theorem gzwInv_transfer_flush {prog : Prog} {gEnv : Env} {cI cI' : Bool} {m1 m3 : Mem} {gw : GzWitness} {ib : BlockId} {sz : Nat}
    (hinv : GzStateInvBase true true cI prog.tags gEnv m1 gw)
    (hmode : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" →
      fld ≠ "reset" → fld ≠ "again" →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hX : readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "have" =
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have")
    (hAg : ∃ v, readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "again" = some v)
    (hSP : ∀ s p, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some s →
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p →
      ∃ s3 p3, readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "skip" = some s3 ∧
        readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p3 ∧
        s3 + p3 = s + p ∧ 0 ≤ s3 ∧ p ≤ p3)
    (hDS : ∀ dw, gw.stream? = some (.inr dw) →
      DeflateStateInv prog.tags gEnv m3 (.ptr gw.gzBid 136) dw ∧
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
      (∃ wrap, readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap ∧ wrap ≠ 0) ∧
      StreamAccumulatorsInit prog.tags m3 (.ptr gw.gzBid 136) ∧ DeflateRestSlack prog.tags m3 dw)
    (hOUT : ∀ outBid outBlk (xOff outOff avOut : Nat), gw.out? = some outBid → m1.blocks outBid = some outBlk →
      readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr outBid (Int64.ofNat outOff)) →
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some avOut →
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) →
      xOff ≤ outOff → outOff + avOut = sz → (∀ j < outOff - xOff, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u) →
      ∃ (outBlk' : Block) (xOff' outOff' avOut' : Nat), m3.blocks outBid = some outBlk' ∧ BlockMetaEq outBlk outBlk' ∧
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff')) ∧
        readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr outBid (Int64.ofNat outOff')) ∧
        readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some avOut' ∧
        xOff' ≤ outOff' ∧ outOff' + avOut' = sz ∧ (∀ j < outOff' - xOff', ∃ u : UInt8, outBlk'.bytes (xOff' + j) = .byte u))
    (hgz3 : HeapRwBlock m3 gw.gzBid 248 8)
    (hpathB : m3.blocks gw.pathBid = m1.blocks gw.pathBid)
    (hmsgB : ∀ mb, gw.msg? = some mb → m3.blocks mb = m1.blocks mb)
    (hib : ∀ blk1, m1.blocks ib = some blk1 → ∃ blk3, m3.blocks ib = some blk3 ∧ BlockMetaEq blk1 blk3 ∧
      (cI' = true →
        ∃ nextIn availIn,
          readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
          readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
          ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
           (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
             ∀ j < availIn, ∃ u : UInt8, blk3.bytes (o + j) = .byte u))))
    (hRst : ∃ v, readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "reset" = some v) :
    GzStateInvBase true true cI' prog.tags gEnv m3 gw := by
  rcases hinv with ⟨hnd, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, mode, fd, size, want, direct, again, past, level,
    strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hmw, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨hd1, hxh, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, _, hdir1, hdir0⟩ := hwrite ⟨hpos, rfl⟩
  rw [hin1] at hin_f; cases hin_f
  obtain ⟨s3, p3, hs3, hp3, hsum, h6, hpp⟩ := hSP skip xPos f10 f13
  have h7' : p3 + s3 ≤ 2 ^ 63 - 1 := by omega
  have h8 : 0 ≤ p3 + (xHave : Int) := by omega
  have h9 : (if true then p3 + (xHave : Int) ≤ 2 ^ 63 - 1 else p3 + (xHave : Int) ≤ 2 ^ 63) := by
    show p3 + (xHave : Int) ≤ 2 ^ 63 - 1
    rw [hxh]; omega
  have h10 : (31153 : Int) = 31153 → 0 ≤ p3 := fun _ => by have := b10 rfl; omega
  have hne_in : ∀ b, b ∈ ({ gw with in? := none } : GzWitness).ownedList → b ≠ ib := fun b hb => gzw_ne_in hnd hinw hb
  have hpa : m3.blocks gw.pathBid = m1.blocks gw.pathBid := hpathB
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" → fld ≠ "reset" → fld ≠ "again" → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h24 hle hne hnr hna z hz => by
    unfold readIntField? at *; rw [hG fld fd hf h24 hle hne hnr hna]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" → fld ≠ "reset" → fld ≠ "again" → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h24 hle hne hnr hna z hz => by
    unfold readNatField? at *; rw [hG fld fd hf h24 hle hne hnr hna]; exact hz
  have rXN : ∀ fld, fld = "have" → ∀ z, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = some z := fun fld hfl z hz => by
    subst hfl; unfold readNatField? at *; rw [hX]; exact hz
  obtain ⟨again3, hag3⟩ := hAg
  refine ⟨hnd, hgz3, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str,
      by rw [hG "path" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hp_fld⟩, ?_,
    31153, fd, sz, want, direct, again3, past, level, strat, s3, err, xHave, p3,
    rI "mode" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ hmode, rI "fd" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f2,
    rN "size" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ hsz, rN "want" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f4,
    rI "direct" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f5, hag3,
    rI "past" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f7, rI "level" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f8,
    rI "strategy" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f9, hs3,
    rI "err" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f11, rXN "have" rfl _ f12, hp3,
    b1, b2, b3, b4, b5, h6, h7', h8, h9, h10, fun h7 => absurd h7 (by decide), ?_, fun h0 => absurd h0 (by omega),
    fun ⟨_, h7⟩ => absurd h7 (by decide), fun _ => ?_⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg; rw [hG "msg" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hmsg
    | some mb =>
      rw [hmg] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmb_ng : mb ≠ gw.gzBid := fun heq => by
        dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd
        simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
      have hmb : m3.blocks mb = m1.blocks mb := hmsgB mb hmg
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hG "msg" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hm_fld⟩
  · intro _; exact hRst
  · obtain ⟨blk3, hb3, hmeta, hinC⟩ := hib inBlk hin_m
    refine ⟨hd1, hxh, ib, blk3, hinw, hb3, hmeta.2.2.2.1.trans hin_k, hmeta.2.2.1.trans hin_p,
      by rw [hmeta.1]; exact hin_sz, by rw [hmeta.2.1]; exact hin_al,
      by rw [hG "in" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hin1,
      hinC,
      hdir1, fun hd0 => ?_⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f,
      hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytesO, hslack⟩ := hdir0 hd0
    obtain ⟨outBlk', xOff', outOff', avOut', hout3, hmetaO, hxn3, hno3, hao3, hle1', hle2', hby3⟩ :=
      hOUT outBid outBlk xOff outOff avOut houtw hout_m hno havo hxnext hle1 hle2 hbytesO
    obtain ⟨D1, D2, D3, D4, D5⟩ := hDS dw hstrw
    exact ⟨outBid, dw, outBlk', xOff', outOff', avOut', houtw, hstrw, hout3, hmetaO.2.2.2.1.trans hout_k,
      hmetaO.2.2.1.trans hout_p, by rw [hmetaO.1]; exact hout_sz, by rw [hmetaO.2.1]; exact hout_al,
      by rw [hG "out" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hout_f,
      D1, D2, D3, D4,
      hxn3, hno3, hao3, hle1', hle2', hby3, D5⟩

/-- The relaxed write-mode invariant after a local effect on `gz_state` confined to `x.next`, `again` and
`next_out`/`avail_out`, given the new output window. -/
theorem gzw_inv_of_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState} {mp : Mem}
    {mr : List (BlockId × Nat × Nat)}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m os)
    (E : OSLocalEffect m mp os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hmr : ∀ r ∈ mr, r.1 = gz ∧ ((8 ≤ r.2.1 ∧ r.2.2 ≤ 16) ∨ (76 ≤ r.2.1 ∧ r.2.2 ≤ 80) ∨ (160 ≤ r.2.1 ∧ r.2.2 ≤ 172)))
    (hfr : ∀ b, b ≠ gz → b ≠ os0.errnoBlk → mp.blocks b = m.blocks b)
    (hgzM : ∀ blk, m.blocks gz = some blk → ∃ blk1, mp.blocks gz = some blk1 ∧ BlockMetaEq blk blk1)
    (hag : ∃ v, readIntField? prog.tags mp (.ptr gz 0) "gz_state" "again" = some v)
    (hwin : ∀ ob sz, readField? prog.tags m (.ptr gz 0) "gz_state" "out" = some (.ptr ob 0) →
      readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
      ∃ xo oo ao', readField? prog.tags mp (.ptr gz 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xo)) ∧
        readField? prog.tags mp (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat oo)) ∧
        readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some ao' ∧ xo ≤ oo ∧ oo + ao' = sz ∧
        ∀ blk, m.blocks ob = some blk → ∀ j < oo - xo, ∃ u : UInt8, blk.bytes (xo + j) = .byte u) :
    ∀ gw : GzWitness, gw.gzBid = gz → GzStateInvBase true true false prog.tags gEnv m gw →
      GzStateInvBase true true false prog.tags gEnv mp gw := by
  have hli0 := hli
  obtain ⟨_, _, _, gwY, sz, _, hgY, _, T2, _, _, _, hsz, h8', _, _, _, _, hdir, _⟩ := hli0
  have hlib := T2.1.1
  have hmodeY := T2.1.2.2.2.2.2.2.1
  have invY := T2.1.2.2.2.2.2.1
  obtain ⟨gzb, hgzb, _⟩ := invY.2.1
  rw [hgY] at hgzb hmodeY
  have hne : gz ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq, ← hgY]; exact (T2.1.2.2.2.2.2.2.2.1 _ (by simp [GzWitness.ownedList])).2
  have hne0 : gz ≠ os0.errnoBlk := by rw [← hlib.2.2.errnoBlkEq]; exact hne
  have G : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "again" →
      readField? prog.tags mp (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld :=
    fun fld fd hf h24 hle hna => readField?_gz_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf (fun r hr _ => by
      have ha := gzw_gzstate_field_again hf hna
      obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> omega)
  have Z : ∀ fld fd, zStreamSchema.field? fld = some fd → (136 + fd.off + fd.sz ≤ 160 ∨ 172 ≤ 136 + fd.off) →
      readField? prog.tags mp (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld :=
    fun fld fd hf hd => readField?_strm_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf (fun r hr _ => by
      obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> omega)
  have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
    rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
  have e0 : (Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int))).toInt.toNat = 0 := by decide
  have e16 : (Int64.ofInt ((0 : Int64).toInt + ((16 : Nat) : Int))).toInt.toNat = 16 := by decide
  have Xh : readField? prog.tags mp (.ptr gz 0) "gzFile_s" "have" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "have" :=
    readField?_eq_of_osLocalEffect_ranges E hgzb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have) (by decide)
      (fun r hr _ => Or.inr (by rw [e0, sizeofTy_int]; obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> (dsimp only [IntKind.bytes, IntKind.bits]; omega)))
  have Xp : readField? prog.tags mp (.ptr gz 0) "gzFile_s" "pos" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" :=
    readField?_eq_of_osLocalEffect_ranges E hgzb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_pos) (by decide)
      (fun r hr _ => by
        rw [e16, h8]
        obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega))
  intro gw hgw inv
  · -- the invariant at `mp`
    have hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by rw [hgw]; exact hmodeY
    have hszw : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by rw [hgw]; exact hsz
    obtain ⟨ib, hinw, hinf⟩ := gzw_in_exists inv hmode hszw (by omega)
    have hnd := inv.1
    have hnd' := hnd
    dsimp only [GzWitness.ownedList] at hnd'
    have htl : ∀ b, b ∈ (gw.pathBid :: (gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList ++
        GzWitness.streamOwnedList gw.stream?)) → b ≠ gw.gzBid := fun b hb e =>
      (List.nodup_cons.mp hnd').1 (by rw [← e]; simpa using hb)
    have hYw : gw = gwY := gzw_gw_unique inv invY (hgw.trans hgY.symm) (by rw [hgw]; exact hmodeY)
    subst hYw
    have hfresh : ∀ b, b ∈ gw.ownedList → b ≠ os0.errnoBlk := fun b hb => (T2.1.2.2.2.2.2.2.2.1 b hb).2
    have hkeep : ∀ b, b ∈ (gw.pathBid :: (gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList ++
        GzWitness.streamOwnedList gw.stream?)) → mp.blocks b = m.blocks b := by
      intro b hb
      have hb' : b ∈ gw.ownedList := List.mem_cons_of_mem _ hb
      exact hfr b (by rw [← hgw]; exact htl b hb) (hfresh b hb')
    have inv0 := inv
    obtain ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := inv0
    have hm : mode = 31153 := by rw [f1] at hmode; exact Option.some.inj hmode
    have hss : size = sz := Option.some.inj (f3.symm.trans hszw)
    have hd0 : direct = 0 := by rw [hgw] at f5; rw [f5] at hdir; exact Option.some.inj hdir
    obtain ⟨rv0, hrv0⟩ := b12 hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hD⟩ := b15 ⟨by omega, hm⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, ho, hs, hob, _, _, _, _, hof, hdsi, hgzh, ⟨w0, hw0, hw0nz⟩,
      hacc, _, _, _, _, _, _, hrs⟩ := hD hd0
    rw [hgw] at hof
    have hdwk : ∀ b ∈ dw.ownedList, mp.blocks b = m.blocks b := fun b hb =>
      hkeep b (by simp [hs, GzWitness.streamOwnedList, hb])
    have hstb := hdwk _ (.head _)
    have hZg : ∀ fld fd, zStreamSchema.field? fld = some fd → (136 + fd.off + fd.sz ≤ 160 ∨ 172 ≤ 136 + fd.off) →
        readField? prog.tags mp (.ptr gw.gzBid 136) "z_stream_s" fld =
          readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld fd hf hd => by rw [hgw]; exact Z fld fd hf hd
    exact gzwInv_transfer_flush (cI' := false) inv hmode hszw (by omega) hinf
      (fun fld fd hf h24 hle _ _ hna => by rw [hgw]; exact G fld fd hf h24 hle hna) (by rw [hgw]; exact Xh)
      (by rw [hgw]; exact hag)
      (fun s p hs' hp => ⟨s, p, by
          rw [hgw] at hs' ⊢
          unfold readIntField? at hs' ⊢; rw [G "skip" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hs',
        by rw [hgw] at hp ⊢; unfold readIntField? at hp ⊢; rw [Xp]; exact hp, rfl, gzw_skip_nonneg inv s hs', Int.le_refl _⟩)
      (fun dw2 hst => by
        rw [hs] at hst; injection hst with hst; injection hst with hst; subst hst
        refine ⟨DeflateStateInv.congr_blocks hdwk
            ⟨hZg "state" _ (by gz_schema_field_tac) (by decide), hZg "zalloc" _ (by gz_schema_field_tac) (by decide),
             hZg "zfree" _ (by gz_schema_field_tac) (by decide), hZg "opaque" _ (by gz_schema_field_tac) (by decide),
             hZg "adler" _ (by gz_schema_field_tac) (by decide)⟩ hdsi,
          by rw [readField?_congr_block prog.tags hstb]; exact hgzh,
          ⟨w0, by rw [readIntField?_congr_block prog.tags hstb]; exact hw0, hw0nz⟩, ?_, hrs.congr_block hstb⟩
        obtain ⟨⟨a1, ha1⟩, ⟨b1', hb1⟩, ⟨c1, hc1'⟩, ⟨d1, hd1⟩⟩ := hacc
        exact ⟨⟨a1, by unfold readNatField? at ha1 ⊢; rw [hZg "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha1⟩,
          ⟨b1', by unfold readNatField? at hb1 ⊢; rw [hZg "total_out" _ (by gz_schema_field_tac) (by decide)]; exact hb1⟩,
          ⟨c1, by unfold readNatField? at hc1' ⊢; rw [hZg "adler" _ (by gz_schema_field_tac) (by decide)]; exact hc1'⟩,
          ⟨d1, by unfold readIntField? at hd1 ⊢; rw [hZg "data_type" _ (by gz_schema_field_tac) (by decide)]; exact hd1⟩⟩)
      (fun ob blk1 xo oo ao hob1 hblk1 _ _ _ _ _ _ => by
        have e1 : outBid = ob := Option.some.inj (ho.symm.trans hob1)
        subst e1
        have e2 : outBlk = blk1 := Option.some.inj (hob.symm.trans hblk1)
        subst e2
        obtain ⟨xo', oo', ao', hxn', hno', hao', hxle, hsum, hby⟩ := hwin outBid sz hof hsz
        refine ⟨outBlk, xo', oo', ao', by rw [hkeep outBid (by simp [ho])]; exact hob, BlockMetaEq.refl _,
          by rw [hgw]; exact hxn', by rw [hgw]; exact hno', by rw [hgw]; exact hao', hxle, hsum, hby outBlk hob⟩)
      (gzw_heapRw_of_meta inv.2.1 (by rw [hgw]; exact hgzM))
      (hkeep _ (.head _))
      (fun mb hm' => hkeep mb (by simp [hm']))
      (fun blk1 hb1 => ⟨blk1, by rw [hkeep ib (by simp [hinw])]; exact hb1, BlockMetaEq.refl _, fun h => by cases h⟩)
      ⟨rv0, by
        rw [hgw] at hrv0 ⊢
        unfold readIntField? at hrv0 ⊢; rw [G "reset" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]
        exact hrv0⟩

/-- `GzCompFlushOut` from a local effect on `gz_state` confined to `x.next`, `again` and `next_out`/`avail_out`, with
an empty output window (`x.next = next_out`) after it. -/
theorem gzw_flushOut_of_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState} {mp : Mem}
    {mr : List (BlockId × Nat × Nat)}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m os)
    (E : OSLocalEffect m mp os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hmr : ∀ r ∈ mr, r.1 = gz ∧ ((8 ≤ r.2.1 ∧ r.2.2 ≤ 16) ∨ (76 ≤ r.2.1 ∧ r.2.2 ≤ 80) ∨ (160 ≤ r.2.1 ∧ r.2.2 ≤ 172)))
    (hfr : ∀ b, b ≠ gz → b ≠ os0.errnoBlk → mp.blocks b = m.blocks b)
    (hgzM : ∀ blk, m.blocks gz = some blk → ∃ blk1, mp.blocks gz = some blk1 ∧ BlockMetaEq blk blk1)
    (hag : ∃ v, readIntField? prog.tags mp (.ptr gz 0) "gz_state" "again" = some v)
    (hwin : ∀ ob sz, readField? prog.tags m (.ptr gz 0) "gz_state" "out" = some (.ptr ob 0) →
      readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
      ∃ xo ao', readField? prog.tags mp (.ptr gz 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xo)) ∧
        readField? prog.tags mp (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat xo)) ∧
        readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some ao' ∧ xo + ao' = sz)
    (hc3 : ∀ ao, readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao → ao ≠ 0 →
      readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some ao)
    (hc4 : ∀ sz, readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some 0 →
      readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
      readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some sz) :
    GzCompFlushOut prog gEnv os0 gz m os mp os := by
  have hli0 := hli
  obtain ⟨_, _, _, gwY, sz, _, hgY, _, T2, _, _, _, hsz, h8', _, _, _, _, hdir, _⟩ := hli0
  have hlib := T2.1.1
  have hmodeY := T2.1.2.2.2.2.2.2.1
  have invY := T2.1.2.2.2.2.2.1
  obtain ⟨gzb, hgzb, _⟩ := invY.2.1
  rw [hgY] at hgzb hmodeY
  have hne : gz ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq, ← hgY]; exact (T2.1.2.2.2.2.2.2.2.1 _ (by simp [GzWitness.ownedList])).2
  have hne0 : gz ≠ os0.errnoBlk := by rw [← hlib.2.2.errnoBlkEq]; exact hne
  have G : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "again" →
      readField? prog.tags mp (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld :=
    fun fld fd hf h24 hle hna => readField?_gz_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf (fun r hr _ => by
      have ha := gzw_gzstate_field_again hf hna
      obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> omega)
  have Z : ∀ fld fd, zStreamSchema.field? fld = some fd → (136 + fd.off + fd.sz ≤ 160 ∨ 172 ≤ 136 + fd.off) →
      readField? prog.tags mp (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld :=
    fun fld fd hf hd => readField?_strm_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf (fun r hr _ => by
      obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> omega)
  have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
    rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
  have e0 : (Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int))).toInt.toNat = 0 := by decide
  have e16 : (Int64.ofInt ((0 : Int64).toInt + ((16 : Nat) : Int))).toInt.toNat = 16 := by decide
  have Xh : readField? prog.tags mp (.ptr gz 0) "gzFile_s" "have" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "have" :=
    readField?_eq_of_osLocalEffect_ranges E hgzb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have) (by decide)
      (fun r hr _ => Or.inr (by rw [e0, sizeofTy_int]; obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> (dsimp only [IntKind.bytes, IntKind.bits]; omega)))
  have Xp : readField? prog.tags mp (.ptr gz 0) "gzFile_s" "pos" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" :=
    readField?_eq_of_osLocalEffect_ranges E hgzb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_pos) (by decide)
      (fun r hr _ => by
        rw [e16, h8]
        obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega))
  refine ⟨hfr, fun fld hf => ?_, hc3, hc4, rfl, ⟨mr, E, fun b ⟨r, hr, hrb⟩ => by rw [← hrb]; exact (hmr r hr).1⟩,
    gzw_inv_of_eff h hli E hmr hfr hgzM hag (fun ob sz hof hsz => let ⟨xo, ao', h1, h2, h3, h4⟩ := hwin ob sz hof hsz;
      ⟨xo, xo, ao', h1, h2, h3, Nat.le_refl _, h4, fun _ _ j hj => absurd hj (by omega)⟩), G, Xp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Z _ _ (by gz_schema_field_tac) (by decide)

theorem gzw_osLE_norm {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)}
    (E : OSLocalEffect m m' os os mr (fun b => False ∨ False ∨ ((m.blocks b).isNone = true ∧ False))
      (fun _ => (False ∧ ¬ False) ∨ False) (fun b => False ∨ (False ∧ (m.blocks b).isSome = true))) :
    OSLocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False) :=
  gzw_osEff_congr (fun _ => ⟨fun h => h, fun h => h⟩) (fun b => ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h,
      False.elim⟩)
    (E.mono (fun _ _ h => h) (fun _ h => h) (fun b h => by rcases h with h | h | ⟨_, h⟩ <;> exact h)
      (fun b h => by rcases h with ⟨h, _⟩ | h <;> exact h))

/-- **The pending-output loop exit and the refill** (`GzwCLPendExitHyp`). -/
theorem gzw_cl_pendExit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Proof.Gzwrite.GzwCLPendExitHyp prog gEnv m0 os0 := by
  intro mE osE gw flush _ mm osm _ m os hli m' os' o1 o2 hP hpt hle
  obtain ⟨fd, ob, o1, q2, hI, hos'⟩ := hP
  subst os'
  have hI0 := hI
  obtain ⟨vg, vz, vx, w, ao, oblk, eblk, hsg, _, hvs, hvo, hsZ, hvn, hvao, hao, hsx, hvx, h21, hob, hle1, hobg, hobe,
    hne, hos, heb, _, _, _, _, _, hfr, hnb, hgzF, herrF, hagv, _⟩ := hI0
  obtain ⟨vz', vx', _b, blk, hsz', hvn', hsx', hvx', _, h1', h2'⟩ := hpt
  have hbl := block_size_lt_2_63 blk
  obtain ⟨_, e1, _, e2⟩ := gzPendInv_align hI hsz' hvn' hsx' hvx' (by omega) (by omega)
  subst e1 e2
  have hq : o1 = o2 := by omega
  subst hq
  -- the loop state at `m`
  obtain ⟨gwY, sz, outBid, dw, xOff, outOff, avOut, hgY, inv, hfresh, hsz, h8, ho, _, ⟨outBlk, hob0, _, _, hosz, _⟩,
    hof, _, _, _, hno, hao0, _, hoa, _⟩ := gzw_cli_defl hli
  obtain ⟨gzb, hgzb, _⟩ := inv.2.1
  rw [hgY] at hgzb
  have hlibm : LibGlobalsOk prog gEnv m0 os0 m os := by
    obtain ⟨_, _, _, _, _, _, _, _, T2, _⟩ := hli; exact T2.1.1
  obtain ⟨eb0, heb0, _⟩ := hlibm.2.2.errnoValid
  rw [hlibm.2.2.errnoBlkEq] at heb0
  have E := gzw_osLE_of_frame2 (os := os) hnb (fun b h1 h2 => hfr b h1 h2) hgzF herrF (by rw [hgzb]; rfl)
    (by rw [heb0]; rfl) hos
  have hmr2 : ∀ r ∈ [(gw.gzBid, 8, 16), (gw.gzBid, 76, 80)], r.1 = gw.gzBid ∧
      ((8 ≤ r.2.1 ∧ r.2.2 ≤ 16) ∨ (76 ≤ r.2.1 ∧ r.2.2 ≤ 80) ∨ (160 ≤ r.2.1 ∧ r.2.2 ≤ 172)) := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨rfl, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · exact ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  have hneo : gw.gzBid ≠ os.errnoBlk := fun e => hne (e.trans hos)
  have Zs : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E hgzb hneo id (fun _ => rfl) hf (fun r hr _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (dsimp only; omega))
  have hob_eq : ob = outBid := by
    have r1 := structAt_readField?_eq_i hsg rfl (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) hvo
    rw [readField?_gz_of_osLocalEffect h E hgzb hneo id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) (fun r hr _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (dsimp only; omega)), hof] at r1
    cases r1; rfl
  subst hob_eq
  have hno' : readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat o1)) :=
    structAt_readField?_eq_i hsZ rfl (by gz_schema_field_tac) hvn
  have hblo := block_size_lt_2_63 outBlk
  have hq1 : o1 = outOff := by
    rw [Zs "next_out" _ (by gz_schema_field_tac), hno] at hno'
    simp only [Option.some.injEq, Val.ptr.injEq, true_and] at hno'
    exact (gzw_int64_ofNat_inj_lt (by omega) (by omega) hno').symm
  subst hq1
  have hao' : readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some ao :=
    gzw_readNat_of_vals hsZ ⟨_, by gz_schema_field_tac⟩ hvao hao
  have hao_m : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some ao := by
    unfold readNatField? at hao' ⊢; rw [← Zs "avail_out" _ (by gz_schema_field_tac)]; exact hao'
  have hxn' : readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat o1)) :=
    structAt_readField?_eq_i hsx rfl (by gz_schema_field_tac) hvx
  have hgzM : ∀ blk1, m.blocks gw.gzBid = some blk1 → ∃ blk2, m'.blocks gw.gzBid = some blk2 ∧ BlockMetaEq blk1 blk2 :=
    fun blk1 hb1 => let ⟨blk2, hb2, hme, _⟩ := hgzF blk1 hb1; ⟨blk2, hb2, hme⟩
  have hao_eq : ao = avOut := by rw [hao0] at hao_m; exact (Option.some.inj hao_m).symm
  subst hao_eq
  refine ⟨vg, vz, w, ob, ao, hsg, hvs, hvo, hsZ, hvao, hao, fun hne0 => ?_, fun h0 m3 m4 m5 hm3 hav3 hm4 hno4 hm5 hxn5 => ?_⟩
  · refine gzw_flushOut_of_eff h hli E hmr2 (fun b h1 h2 => hfr b h1 h2) hgzM hagv
      (fun ob' sz' hof' hsz' => by
        have e : ob' = ob := by rw [hof] at hof'; cases hof'; rfl
        subst e
        have e2 : sz' = sz := by rw [hsz] at hsz'; cases hsz'; rfl
        subst e2
        exact ⟨o1, ao, hxn', hno', hao', by omega⟩) (fun a ha _ => by rw [hao_m] at ha; cases ha; exact hao')
      (fun _ h0 _ => by rw [hao_m] at h0; cases h0; exact absurd rfl hne0)
  · subst h0
    -- the refill stores
    obtain ⟨gz2, hgz2, hme2⟩ := hgzM gzb hgzb
    obtain ⟨gz3, hgz3, hme3, _⟩ := hm3.2.2 gz2 hgz2
    obtain ⟨gz4, hgz4, hme4, _⟩ := hm4.2.2 gz3 hgz3
    obtain ⟨gz5, hgz5, hme5, _⟩ := hm5.2.2 gz4 hgz4
    have Es : OSLocalEffect m' m5 os os [(gw.gzBid, 168, 172), (gw.gzBid, 160, 168), (gw.gzBid, 8, 16)]
        (fun _ => False) (fun _ => False) (fun _ => False) :=
      (((OSLocalEffect.refl_mr m' os _).step_range_mem hm3 (by rw [hgz2]; rfl) (.head _) (Nat.le_refl _)
        (Nat.le_refl _)).step_range_mem hm4 (by rw [hgz3]; rfl) (.tail _ (.head _)) (Nat.le_refl _)
        (Nat.le_refl _)).step_range_mem hm5 (by rw [hgz4]; rfl) (.tail _ (.tail _ (.head _))) (Nat.le_refl _)
        (Nat.le_refl _)
    have E35 : OSLocalEffect m3 m5 os os [(gw.gzBid, 160, 168), (gw.gzBid, 8, 16)]
        (fun _ => False) (fun _ => False) (fun _ => False) :=
      ((OSLocalEffect.refl_mr m3 os _).step_range_mem hm4 (by rw [hgz3]; rfl) (.head _) (Nat.le_refl _)
        (Nat.le_refl _)).step_range_mem hm5 (by rw [hgz4]; rfl) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)
    have E45 : OSLocalEffect m4 m5 os os [(gw.gzBid, 8, 16)] (fun _ => False) (fun _ => False) (fun _ => False) :=
      (OSLocalEffect.refl_mr m4 os _).step_range_mem hm5 (by rw [hgz4]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _)
    have Etot := gzw_osLE_norm (E.trans Es)
    have hav5 : readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some w.toNat := by
      unfold readNatField?
      rw [readField?_strm_of_osLocalEffect h E35 hgz3 hneo id (fun _ => rfl)
        (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) (fun r hr _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only; omega)), hav3]; rfl
    have hno5 : readField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat 0)) := by
      rw [readField?_strm_of_osLocalEffect h E45 hgz4 hneo id (fun _ => rfl)
        (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _) (fun r hr _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr; dsimp only; omega), hno4]; rfl
    have hszw : ∀ sz', readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz' → w.toNat = sz' := by
      intro sz' hsz'
      have r1 := structAt_readField?_eq_i hsg rfl (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hvs
      rw [readField?_gz_of_osLocalEffect h E hgzb hneo id (fun _ => rfl)
        (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) (fun r hr _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only; omega))] at r1
      unfold readNatField? at hsz'; rw [r1] at hsz'
      simp [IntKind.signed] at hsz'; exact hsz'
    refine gzw_flushOut_of_eff h hli Etot (fun r hr => ?_) (fun b h1 h2 => ?_) (fun blk1 hb1 => ?_) ?_
      (fun ob' sz' hof' hsz' => by
        have e : ob' = ob := by rw [hof] at hof'; cases hof'; rfl
        subst e
        exact ⟨0, sz', by rw [hxn5]; rfl, hno5, by rw [hav5, hszw sz' hsz'], by omega⟩)
      (fun a ha hne0 => by rw [hao_m] at ha; cases ha; exact absurd rfl hne0)
      (fun sz' _ hsz' => by rw [hav5, hszw sz' hsz'])
    · rcases List.mem_append.mp hr with hr | hr
      · exact hmr2 r hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨rfl, Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
        · exact ⟨rfl, Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
        · exact ⟨rfl, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · rw [hm5.2.1 b h1, hm4.2.1 b h1, hm3.2.1 b h1]; exact hfr b h1 h2
    · rw [hgzb] at hb1; cases hb1
      exact ⟨gz5, hgz5, ((hme2.trans hme3).trans hme4).trans hme5⟩
    · obtain ⟨v, hv⟩ := hagv
      refine ⟨v, ?_⟩
      unfold readIntField? at hv ⊢
      rw [readField?_gz_of_osLocalEffect h Es hgz2 hneo id (fun _ => rfl)
        (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) (fun r hr _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> (dsimp only; omega))]
      exact hv

/-- The loop invariant after a local effect on `gz_state` confined to `x.next`, `again` and `next_out`/`avail_out`,
given the new output window. -/
theorem gzw_cli_of_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState} {mp : Mem}
    {mr : List (BlockId × Nat × Nat)}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m os)
    (E : OSLocalEffect m mp os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hmr : ∀ r ∈ mr, r.1 = gz ∧ ((8 ≤ r.2.1 ∧ r.2.2 ≤ 16) ∨ (76 ≤ r.2.1 ∧ r.2.2 ≤ 80) ∨ (160 ≤ r.2.1 ∧ r.2.2 ≤ 172)))
    (hfr : ∀ b, b ≠ gz → b ≠ os0.errnoBlk → mp.blocks b = m.blocks b)
    (hgzM : ∀ blk, m.blocks gz = some blk → ∃ blk1, mp.blocks gz = some blk1 ∧ BlockMetaEq blk blk1)
    (hag : ∃ v, readIntField? prog.tags mp (.ptr gz 0) "gz_state" "again" = some v)
    (hwin : ∀ ob sz, readField? prog.tags m (.ptr gz 0) "gz_state" "out" = some (.ptr ob 0) →
      readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
      ∃ xo oo ao', readField? prog.tags mp (.ptr gz 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xo)) ∧
        readField? prog.tags mp (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat oo)) ∧
        readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some ao' ∧ xo ≤ oo ∧ oo + ao' = sz ∧
        ∀ blk, m.blocks ob = some blk → ∀ j < oo - xo, ∃ u : UInt8, blk.bytes (xo + j) = .byte u) :
    GzwCLI prog gEnv m0 os0 gz flush mm osm mp os := by
  have hli0 := hli
  obtain ⟨_, _, _, gwY, sz, _, hgY, _, T2, _, _, _, hsz, h8', _, _, _, _, hdir, _⟩ := hli0
  have hlib := T2.1.1
  have hmodeY := T2.1.2.2.2.2.2.2.1
  have invY := T2.1.2.2.2.2.2.1
  obtain ⟨gzb, hgzb, _⟩ := invY.2.1
  rw [hgY] at hgzb hmodeY
  have hne : gz ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq, ← hgY]; exact (T2.1.2.2.2.2.2.2.2.1 _ (by simp [GzWitness.ownedList])).2
  have hne0 : gz ≠ os0.errnoBlk := by rw [← hlib.2.2.errnoBlkEq]; exact hne
  have G : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "again" →
      readField? prog.tags mp (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld :=
    fun fld fd hf h24 hle hna => readField?_gz_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf (fun r hr _ => by
      have ha := gzw_gzstate_field_again hf hna
      obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> omega)
  have Z : ∀ fld fd, zStreamSchema.field? fld = some fd → (136 + fd.off + fd.sz ≤ 160 ∨ 172 ≤ 136 + fd.off) →
      readField? prog.tags mp (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld :=
    fun fld fd hf hd => readField?_strm_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf (fun r hr _ => by
      obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> omega)
  have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
    rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
  have e0 : (Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int))).toInt.toNat = 0 := by decide
  have e16 : (Int64.ofInt ((0 : Int64).toInt + ((16 : Nat) : Int))).toInt.toNat = 16 := by decide
  have Xh : readField? prog.tags mp (.ptr gz 0) "gzFile_s" "have" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "have" :=
    readField?_eq_of_osLocalEffect_ranges E hgzb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have) (by decide)
      (fun r hr _ => Or.inr (by rw [e0, sizeofTy_int]; obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr <;> (dsimp only [IntKind.bytes, IntKind.bits]; omega)))
  have Xp : readField? prog.tags mp (.ptr gz 0) "gzFile_s" "pos" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" :=
    readField?_eq_of_osLocalEffect_ranges E hgzb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_pos) (by decide)
      (fun r hr _ => by
        rw [e16, h8]
        obtain ⟨_, h1 | h1 | h1⟩ := hmr r hr
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega))
  exact gzw_cli_flushRel hli hfr (fun fld hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> exact Z _ _ (by gz_schema_field_tac) (by decide)) rfl
    ⟨mr, E, fun b ⟨r, hr, hrb⟩ => by rw [← hrb]; exact (hmr r hr).1⟩
    (gzw_inv_of_eff h hli E hmr hfr hgzM hag hwin) G Xp

end Zlib.Proof
