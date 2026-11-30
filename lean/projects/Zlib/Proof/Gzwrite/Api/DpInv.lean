import Zlib.Proof.Gzwrite.Api.Lvst

/-! # The gz invariant across `deflateParams` (`Zlib.Proof.GzwriteApiDpInv`)

`gzwa_inv_dp`: `GzStateInvBase` of a write handle with `size > 0`, `direct = 0` after a call that keeps the
`gz_state` fields below `strm` and the `gzFile_s` fields, keeps the path / message blocks, re-establishes the
deflate-stream facts, keeps the input clause, and advances the output window inside `state->out`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

theorem gzwa_inv_dp {prog : Prog} {gEnv : Env} {m1 m3 : Mem} {gw : GzWitness} {sz : Nat}
    (hinv : GzStateInv prog.tags gEnv m1 gw)
    (hmode : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hdir : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0)
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hX : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") → readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hgz3 : HeapRwBlock m3 gw.gzBid 248 8)
    (hpathB : m3.blocks gw.pathBid = m1.blocks gw.pathBid)
    (hmsgB : ∀ mb, gw.msg? = some mb → m3.blocks mb = m1.blocks mb)
    (hDS : ∀ dw, gw.stream? = some (.inr dw) →
      DeflateStateInv prog.tags gEnv m3 (.ptr gw.gzBid 136) dw ∧
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
      (∃ wrap, readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap ∧ wrap ≠ 0) ∧
      StreamAccumulatorsInit prog.tags m3 (.ptr gw.gzBid 136) ∧ DeflateRestSlack prog.tags m3 dw)
    (hIn : ∀ ib blk1, gw.in? = some ib → m1.blocks ib = some blk1 → ∃ blk3, m3.blocks ib = some blk3 ∧ BlockMetaEq blk1 blk3 ∧
        ∃ nextIn availIn,
          readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
          readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
          ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
           (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
             ∀ j < availIn, ∃ u : UInt8, blk3.bytes (o + j) = .byte u)))
    (hOut : ∀ outBid outBlk outOff avOut xOff, gw.out? = some outBid → m1.blocks outBid = some outBlk →
      readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr outBid (Int64.ofNat outOff)) →
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some avOut →
      xOff ≤ outOff → outOff + avOut = sz → (∀ j < outOff - xOff, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u) →
      ∃ outBlk' outOff' avOut', m3.blocks outBid = some outBlk' ∧ BlockMetaEq outBlk outBlk' ∧
        readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr outBid (Int64.ofNat outOff')) ∧
        readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some avOut' ∧
        xOff ≤ outOff' ∧ outOff' + avOut' = outOff + avOut ∧
        (∀ j < outOff' - xOff, ∃ u : UInt8, outBlk'.bytes (xOff + j) = .byte u)) :
    GzStateInv prog.tags gEnv m3 gw := by
  rcases hinv with ⟨hnd, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, mode, fd, size, want, direct, again, past, level,
    strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hmw, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  rw [hdir] at f5; cases f5
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h1 z hz => by
    unfold readIntField? at *; rw [hG fld fd hf h1]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h1 z hz => by
    unfold readNatField? at *; rw [hG fld fd hf h1]; exact hz
  refine ⟨hnd, hgz3, ⟨plen, hp_blk.congr_blocks hpathB, strlenAt_congr_block hpathB hp_str,
      by rw [hG "path" _ (by gz_schema_field_tac) (by decide)]; exact hp_fld⟩, ?_,
    31153, fd, sz, want, 0, again, past, level, strat, skip, err, xHave, xPos,
    rI "mode" _ (by gz_schema_field_tac) (by decide) _ hmode, rI "fd" _ (by gz_schema_field_tac) (by decide) _ f2,
    rN "size" _ (by gz_schema_field_tac) (by decide) _ hsz, rN "want" _ (by gz_schema_field_tac) (by decide) _ f4,
    rI "direct" _ (by gz_schema_field_tac) (by decide) _ hdir, rI "again" _ (by gz_schema_field_tac) (by decide) _ f6,
    rI "past" _ (by gz_schema_field_tac) (by decide) _ f7, rI "level" _ (by gz_schema_field_tac) (by decide) _ f8,
    rI "strategy" _ (by gz_schema_field_tac) (by decide) _ f9, rI "skip" _ (by gz_schema_field_tac) (by decide) _ f10,
    rI "err" _ (by gz_schema_field_tac) (by decide) _ f11,
    by unfold readNatField? at *; rw [hX "have" (Or.inl rfl)]; exact f12,
    by unfold readIntField? at *; rw [hX "pos" (Or.inr (Or.inr rfl))]; exact f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, fun h7 => absurd h7 (by decide), ?_, fun h0 => absurd h0 (by omega),
    fun ⟨_, h7⟩ => absurd h7 (by decide), fun _ => ?_⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg; rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hmsg
    | some mb =>
      rw [hmg] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmb : m3.blocks mb = m1.blocks mb := hmsgB mb hmg
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hm_fld⟩
  · intro hw; obtain ⟨rst, hrst⟩ := hmw hw; exact ⟨rst, rI "reset" _ (by gz_schema_field_tac) (by decide) _ hrst⟩
  · obtain ⟨hd1, hxh, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, _, hdir1, hdir0⟩ := hwrite ⟨hpos, rfl⟩
    obtain ⟨blk3, hb3, hmeta, hinC⟩ := hIn inBid inBlk hinw hin_m
    refine ⟨hd1, hxh, inBid, blk3, hinw, hb3, hmeta.2.2.2.1.trans hin_k, hmeta.2.2.1.trans hin_p,
      by rw [hmeta.1]; exact hin_sz, by rw [hmeta.2.1]; exact hin_al,
      by rw [hG "in" _ (by gz_schema_field_tac) (by decide)]; exact hin_f, fun _ => hinC, hdir1, fun _ => ?_⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f,
      _, _, _, _, hxnext, hno, havo, hle1, hle2, hbytesO, _⟩ := hdir0 rfl
    obtain ⟨D1, D2, D3, D4, D5⟩ := hDS dw hstrw
    obtain ⟨outBlk', outOff', avOut', hob', hmetaO, hno', havo', hle1', hsum', hbytes'⟩ :=
      hOut outBid outBlk outOff avOut xOff houtw hout_m hno havo hle1 hle2 hbytesO
    exact ⟨outBid, dw, outBlk', xOff, outOff', avOut', houtw, hstrw, hob', hmetaO.2.2.2.1.trans hout_k,
      hmetaO.2.2.1.trans hout_p, by rw [hmetaO.1]; exact hout_sz, by rw [hmetaO.2.1]; exact hout_al,
      by rw [hG "out" _ (by gz_schema_field_tac) (by decide)]; exact hout_f,
      D1, D2, D3, D4, by rw [hX "next" (Or.inr (Or.inl rfl))]; exact hxnext, hno', havo', hle1', by omega, hbytes', D5⟩

end Zlib.Proof.GzwriteApi
