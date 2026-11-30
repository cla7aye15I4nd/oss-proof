import Zlib.Proof.Gzwrite.InvTransferS

/-! # `gzwInv_transfer` across `deflate`: new output window supplied (`Zlib.Proof.GzwriteInvTransferD`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwInv_transfer_defl {prog : Prog} {gEnv : Env} {cI cI' : Bool} {m1 m3 : Mem} {gw : GzWitness} {ib : BlockId} {sz : Nat}
    (hinv : GzStateInvBase true true cI prog.tags gEnv m1 gw)
    (hmode : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" →
      fld ≠ "reset" →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hX : ∀ fld, (fld = "have" ∨ fld = "next") → readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld)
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
      xOff ≤ outOff → outOff + avOut = sz → (∀ j < outOff - xOff, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u) →
      ∃ (outBlk' : Block) (outOff' avOut' : Nat), m3.blocks outBid = some outBlk' ∧ BlockMetaEq outBlk outBlk' ∧
        readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr outBid (Int64.ofNat outOff')) ∧
        readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some avOut' ∧
        xOff ≤ outOff' ∧ outOff' + avOut' = sz ∧ (∀ j < outOff' - xOff, ∃ u : UInt8, outBlk'.bytes (xOff + j) = .byte u))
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
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" → fld ≠ "reset" → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h24 hle hne hnr z hz => by
    unfold readIntField? at *; rw [hG fld fd hf h24 hle hne hnr]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" → fld ≠ "reset" → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h24 hle hne hnr z hz => by
    unfold readNatField? at *; rw [hG fld fd hf h24 hle hne hnr]; exact hz
  have rXI : ∀ fld, (fld = "have" ∨ fld = "next") → ∀ z, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = some z := fun fld hfl z hz => by
    unfold readIntField? at *; rw [hX fld hfl]; exact hz
  have rXN : ∀ fld, (fld = "have" ∨ fld = "next") → ∀ z, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = some z := fun fld hfl z hz => by
    unfold readNatField? at *; rw [hX fld hfl]; exact hz
  refine ⟨hnd, hgz3, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str,
      by rw [hG "path" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide)]; exact hp_fld⟩, ?_,
    31153, fd, sz, want, direct, again, past, level, strat, s3, err, xHave, p3,
    rI "mode" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ hmode, rI "fd" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ f2,
    rN "size" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ hsz, rN "want" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ f4,
    rI "direct" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ f5, rI "again" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ f6,
    rI "past" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ f7, rI "level" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ f8,
    rI "strategy" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ f9, hs3,
    rI "err" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) _ f11, rXN "have" (Or.inl rfl) _ f12, hp3,
    b1, b2, b3, b4, b5, h6, h7', h8, h9, h10, fun h7 => absurd h7 (by decide), ?_, fun h0 => absurd h0 (by omega),
    fun ⟨_, h7⟩ => absurd h7 (by decide), fun _ => ?_⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg; rw [hG "msg" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide)]; exact hmsg
    | some mb =>
      rw [hmg] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmb_ng : mb ≠ gw.gzBid := fun heq => by
        dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd
        simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
      have hmb : m3.blocks mb = m1.blocks mb := hmsgB mb hmg
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hG "msg" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide)]; exact hm_fld⟩
  · intro _; exact hRst
  · obtain ⟨blk3, hb3, hmeta, hinC⟩ := hib inBlk hin_m
    refine ⟨hd1, hxh, ib, blk3, hinw, hb3, hmeta.2.2.2.1.trans hin_k, hmeta.2.2.1.trans hin_p,
      by rw [hmeta.1]; exact hin_sz, by rw [hmeta.2.1]; exact hin_al,
      by rw [hG "in" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide)]; exact hin1,
      hinC,
      hdir1, fun hd0 => ?_⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f,
      hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytesO, hslack⟩ := hdir0 hd0
    obtain ⟨outBlk', outOff', avOut', hout3, hmetaO, hno3, hao3, hle1', hle2', hby3⟩ :=
      hOUT outBid outBlk xOff outOff avOut houtw hout_m hno havo hle1 hle2 hbytesO
    obtain ⟨D1, D2, D3, D4, D5⟩ := hDS dw hstrw
    exact ⟨outBid, dw, outBlk', xOff, outOff', avOut', houtw, hstrw, hout3, hmetaO.2.2.2.1.trans hout_k,
      hmetaO.2.2.1.trans hout_p, by rw [hmetaO.1]; exact hout_sz, by rw [hmetaO.2.1]; exact hout_al,
      by rw [hG "out" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide)]; exact hout_f,
      D1, D2, D3, D4,
      by rw [hX "next" (Or.inr rfl)]; exact hxnext, hno3, hao3, hle1', hle2', hby3, D5⟩

end Zlib.Proof
