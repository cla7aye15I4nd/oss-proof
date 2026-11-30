import Zlib.Proof.Gzwrite.InvTransfer

/-! # `gzwInv_transfer` across a `gz_error` call: `err` / `msg` and the witness's `msg?` change
(`Zlib.Proof.GzwriteInvTransferM`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwInv_transfer_msg {prog : Prog} {gEnv : Env} {cI cI' : Bool} {m1 m3 : Mem} {gw : GzWitness} {ib : BlockId} {sz : Nat}
    (hinv : GzStateInvBase true true cI prog.tags gEnv m1 gw)
    (hmode : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" →
      fld ≠ "err" → fld ≠ "msg" →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hX : ∀ fld, (fld = "have" ∨ fld = "next") → readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hSP : ∀ s p, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some s →
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p →
      ∃ s3 p3, readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "skip" = some s3 ∧
        readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p3 ∧
        s3 + p3 = s + p ∧ 0 ≤ s3 ∧ p ≤ p3)
    (hS : ∀ fld fd, zStreamSchema.field? fld = some fd → 16 ≤ fd.off →
      readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hgz3 : HeapRwBlock m3 gw.gzBid 248 8)
    (hoth : ∀ b ∈ gw.ownedList, b ≠ gw.gzBid → b ≠ ib → gw.msg? ≠ some b → m3.blocks b = m1.blocks b)
    (hib : ∀ blk1, m1.blocks ib = some blk1 → ∃ blk3, m3.blocks ib = some blk3 ∧ BlockMetaEq blk1 blk3 ∧
      (cI' = true →
        ∃ nextIn availIn,
          readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
          readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
          ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
           (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
             ∀ j < availIn, ∃ u : UInt8, blk3.bytes (o + j) = .byte u))))
    {mb2? : Option BlockId} {e2 : Int}
    (hnd2 : ({ gw with msg? := mb2? } : GzWitness).ownedList.Nodup)
    (herr2 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some e2)
    (hb2 : mb2?.isSome = true → e2 ≠ -4)
    (hb2r : -5 ≤ e2 ∧ e2 ≤ 0)
    (hmsgN : mb2? = none → readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "msg" = some .null)
    (hmsgS : ∀ mb, mb2? = some mb → ∃ mlen, HeapRwBlock m3 mb (mlen + 1) 1 ∧ m3.strlenAt mb 0 = some mlen ∧
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0)) :
    GzStateInvBase true true cI' prog.tags gEnv m3 { gw with msg? := mb2? } := by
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
  have hpa : m3.blocks gw.pathBid = m1.blocks gw.pathBid := hoth _ (by simp [GzWitness.ownedList])
    (fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq]))
    (hne_in _ (by simp [GzWitness.ownedList])) (fun hm => by
      have hnd' := hnd
      dsimp only [GzWitness.ownedList] at hnd'; rw [hm] at hnd'
      simp only [Option.toList_some, List.cons_append] at hnd'
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (by simp))
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" → fld ≠ "err" → fld ≠ "msg" → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h24 hle hne hne1 hne2 z hz => by
    unfold readIntField? at *; rw [hG fld fd hf h24 hle hne hne1 hne2]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" → fld ≠ "err" → fld ≠ "msg" → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h24 hle hne hne1 hne2 z hz => by
    unfold readNatField? at *; rw [hG fld fd hf h24 hle hne hne1 hne2]; exact hz
  have rXI : ∀ fld, (fld = "have" ∨ fld = "next") → ∀ z, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = some z := fun fld hfl z hz => by
    unfold readIntField? at *; rw [hX fld hfl]; exact hz
  have rXN : ∀ fld, (fld = "have" ∨ fld = "next") → ∀ z, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = some z := fun fld hfl z hz => by
    unfold readNatField? at *; rw [hX fld hfl]; exact hz
  have rSN : ∀ fld fd, zStreamSchema.field? fld = some fd → 16 ≤ fd.off → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = some z := fun fld fd hf hle z hz => by
    unfold readNatField? at *; rw [hS fld fd hf hle]; exact hz
  have rSI : ∀ fld fd, zStreamSchema.field? fld = some fd → 16 ≤ fd.off → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = some z := fun fld fd hf hle z hz => by
    unfold readIntField? at *; rw [hS fld fd hf hle]; exact hz
  refine ⟨hnd2, hgz3, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str,
      by rw [hG "path" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hp_fld⟩, ?_,
    31153, fd, sz, want, direct, again, past, level, strat, s3, e2, xHave, p3,
    rI "mode" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ hmode, rI "fd" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f2,
    rN "size" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ hsz, rN "want" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f4,
    rI "direct" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f5, rI "again" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f6,
    rI "past" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f7, rI "level" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f8,
    rI "strategy" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ f9, hs3,
    herr2, rXN "have" (Or.inl rfl) _ f12, hp3,
    b1, ⟨hb2, hb2r⟩, b3, b4, b5, h6, h7', h8, h9, h10, fun h7 => absurd h7 (by decide), ?_, fun h0 => absurd h0 (by omega),
    fun ⟨_, h7⟩ => absurd h7 (by decide), fun _ => ?_⟩
  · cases hm : mb2? with
    | none => exact hmsgN hm
    | some mb => exact hmsgS mb hm
  · intro hw; obtain ⟨rst, hrst⟩ := hmw hw; exact ⟨rst, rI "reset" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide) _ hrst⟩
  · obtain ⟨blk3, hb3, hmeta, hinC⟩ := hib inBlk hin_m
    refine ⟨hd1, hxh, ib, blk3, hinw, hb3, hmeta.2.2.2.1.trans hin_k, hmeta.2.2.1.trans hin_p,
      by rw [hmeta.1]; exact hin_sz, by rw [hmeta.2.1]; exact hin_al,
      by rw [hG "in" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hin1,
      hinC,
      hdir1, fun hd0 => ?_⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f,
      hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytesO, hslack⟩ := hdir0 hd0
    have hout_eq : m3.blocks outBid = m1.blocks outBid := hoth outBid (by simp [GzWitness.ownedList, houtw])
      (gw_owned_other_ne hnd (by simp [houtw])).2.1 (hne_in outBid (by simp [GzWitness.ownedList, houtw]))
      (gw_owned_other_ne hnd (by simp [houtw])).2.2
    have hdw_eq : ∀ b ∈ dw.ownedList, m3.blocks b = m1.blocks b := fun b hb =>
      hoth b (by simp [GzWitness.ownedList, hstrw, GzWitness.streamOwnedList, hb])
        (gw_owned_other_ne hnd (by simp [hstrw, GzWitness.streamOwnedList, hb])).2.1
        (hne_in b (by simp [GzWitness.ownedList, hstrw, GzWitness.streamOwnedList, hb]))
        (gw_owned_other_ne hnd (by simp [hstrw, GzWitness.streamOwnedList, hb])).2.2
    have hst_eq := hdw_eq dw.stBid (.head _)
    exact ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_eq.trans hout_m, hout_k, hout_p, hout_sz,
      hout_al, by rw [hG "out" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hout_f,
      DeflateStateInv.congr_blocks hdw_eq
        ⟨hS "state" _ (by gz_schema_field_tac) (by decide), hS "zalloc" _ (by gz_schema_field_tac) (by decide),
         hS "zfree" _ (by gz_schema_field_tac) (by decide), hS "opaque" _ (by gz_schema_field_tac) (by decide),
         hS "adler" _ (by gz_schema_field_tac) (by decide)⟩ hdw,
      by rw [readField?_congr_block prog.tags hst_eq]; exact hgzhd,
      ⟨wrap_v, by rw [readIntField?_congr_block prog.tags hst_eq]; exact hwrap_f, hwrap_nz⟩,
      ⟨let ⟨z, hz⟩ := hacc.1; ⟨z, rSN "total_in" _ (by gz_schema_field_tac) (by decide) _ hz⟩,
       let ⟨z, hz⟩ := hacc.2.1; ⟨z, rSN "total_out" _ (by gz_schema_field_tac) (by decide) _ hz⟩,
       let ⟨z, hz⟩ := hacc.2.2.1; ⟨z, rSN "adler" _ (by gz_schema_field_tac) (by decide) _ hz⟩,
       let ⟨z, hz⟩ := hacc.2.2.2; ⟨z, rSI "data_type" _ (by gz_schema_field_tac) (by decide) _ hz⟩⟩,
      by rw [hX "next" (Or.inr rfl)]; exact hxnext, by rw [hS "next_out" _ (by gz_schema_field_tac) (by decide)]; exact hno,
      rSN "avail_out" _ (by gz_schema_field_tac) (by decide) _ havo, hle1, hle2, hbytesO,
      hslack.congr_block hst_eq⟩

end Zlib.Proof
