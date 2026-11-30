import Zlib.Proof.Gzwrite.Wr.InvT

/-! # `level` / `strategy` frame (`Zlib.Proof.GzwriteApiLvst`)

`gzwa_inv_lvst`: `GzStateInvBase` of a write handle survives any change confined to the `gz_state` fields
`level` / `strategy` (bytes `[96, 104)`), as long as both stay readable `int`s.  No invariant clause constrains
their values (`GzStateInvBase` only asks `∃ level strategy, readIntField? … = some …`; `GzResetPre` likewise), so
the stores of `gzsetparams` are a pure frame fact. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

theorem gzwa_inv_lvst {prog : Prog} {gEnv : Env} {c : Bool} {m1 m3 : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase true true c prog.tags gEnv m1 gw)
    (hmode : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → (fd.off + fd.sz ≤ 96 ∨ 104 ≤ fd.off) →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hX : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") → readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hS : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hgz3 : HeapRwBlock m3 gw.gzBid 248 8)
    (hoth : ∀ b ∈ gw.ownedList, b ≠ gw.gzBid → m3.blocks b = m1.blocks b)
    (hlv : ∃ l, readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "level" = some l)
    (hst : ∃ s, readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "strategy" = some s) :
    GzStateInvBase true true c prog.tags gEnv m3 gw := by
  rcases hinv with ⟨hnd, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, mode, fd, size, want, direct, again, past, level,
    strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hmw, hsz0, _, hwrite⟩
  rw [hmode] at f1; cases f1
  obtain ⟨level3, hl3⟩ := hlv
  obtain ⟨strat3, hs3⟩ := hst
  have hpa : m3.blocks gw.pathBid = m1.blocks gw.pathBid := hoth _ (by simp [GzWitness.ownedList])
    (fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq]))
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd → (fd.off + fd.sz ≤ 96 ∨ 104 ≤ fd.off) → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h1 z hz => by
    unfold readIntField? at *; rw [hG fld fd hf h1]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd → (fd.off + fd.sz ≤ 96 ∨ 104 ≤ fd.off) → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h1 z hz => by
    unfold readNatField? at *; rw [hG fld fd hf h1]; exact hz
  have rSN : ∀ fld fd, zStreamSchema.field? fld = some fd → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = some z := fun fld fd hf z hz => by
    unfold readNatField? at *; rw [hS fld fd hf]; exact hz
  have rSI : ∀ fld fd, zStreamSchema.field? fld = some fd → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = some z := fun fld fd hf z hz => by
    unfold readIntField? at *; rw [hS fld fd hf]; exact hz
  refine ⟨hnd, hgz3, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str,
      by rw [hG "path" _ (by gz_schema_field_tac) (by decide)]; exact hp_fld⟩, ?_,
    31153, fd, size, want, direct, again, past, level3, strat3, skip, err, xHave, xPos,
    rI "mode" _ (by gz_schema_field_tac) (by decide) _ hmode, rI "fd" _ (by gz_schema_field_tac) (by decide) _ f2,
    rN "size" _ (by gz_schema_field_tac) (by decide) _ f3, rN "want" _ (by gz_schema_field_tac) (by decide) _ f4,
    rI "direct" _ (by gz_schema_field_tac) (by decide) _ f5, rI "again" _ (by gz_schema_field_tac) (by decide) _ f6,
    rI "past" _ (by gz_schema_field_tac) (by decide) _ f7, hl3, hs3,
    rI "skip" _ (by gz_schema_field_tac) (by decide) _ f10,
    rI "err" _ (by gz_schema_field_tac) (by decide) _ f11,
    by unfold readNatField? at *; rw [hX "have" (Or.inl rfl)]; exact f12,
    by unfold readIntField? at *; rw [hX "pos" (Or.inr (Or.inr rfl))]; exact f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, fun h7 => absurd h7 (by decide), ?_, ?_,
    fun ⟨_, h7⟩ => absurd h7 (by decide), fun hw => ?_⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg; rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hmsg
    | some mb =>
      rw [hmg] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmb_ng : mb ≠ gw.gzBid := fun heq => by
        dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd
        simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
      have hmb : m3.blocks mb = m1.blocks mb := hoth mb (by simp [GzWitness.ownedList, hmg]) hmb_ng
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hm_fld⟩
  · intro hw; obtain ⟨rst, hrst⟩ := hmw hw; exact ⟨rst, rI "reset" _ (by gz_schema_field_tac) (by decide) _ hrst⟩
  · intro h0
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hsz0 h0
    exact ⟨a1, a2, a3, a4, a5, rSN "avail_in" _ (by gz_schema_field_tac) _ a6, a7⟩
  · obtain ⟨hd1, hxh, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, hinC, hdir1, hdir0⟩ := hwrite hw
    have hin_eq : m3.blocks inBid = m1.blocks inBid := hoth inBid (by simp [GzWitness.ownedList, hinw])
      (gw_owned_other_ne hnd (by simp [hinw])).2.1
    refine ⟨hd1, hxh, inBid, inBlk, hinw, hin_eq.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
      by rw [hG "in" _ (by gz_schema_field_tac) (by decide)]; exact hin_f, fun hc => ?_, hdir1, fun hd0 => ?_⟩
    · obtain ⟨nI, aI, h1, h2, h3⟩ := hinC hc
      exact ⟨nI, aI, by rw [hS "next_in" _ (by gz_schema_field_tac)]; exact h1, rSN "avail_in" _ (by gz_schema_field_tac) _ h2, h3⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f,
      hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytesO, hslack⟩ := hdir0 hd0
    have hout_eq : m3.blocks outBid = m1.blocks outBid := hoth outBid (by simp [GzWitness.ownedList, houtw])
      (gw_owned_other_ne hnd (by simp [houtw])).2.1
    have hdw_eq : ∀ b ∈ dw.ownedList, m3.blocks b = m1.blocks b := fun b hb =>
      hoth b (by simp [GzWitness.ownedList, hstrw, GzWitness.streamOwnedList, hb])
        (gw_owned_other_ne hnd (by simp [hstrw, GzWitness.streamOwnedList, hb])).2.1
    have hst_eq := hdw_eq dw.stBid (.head _)
    exact ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_eq.trans hout_m, hout_k, hout_p, hout_sz,
      hout_al, by rw [hG "out" _ (by gz_schema_field_tac) (by decide)]; exact hout_f,
      DeflateStateInv.congr_blocks hdw_eq
        ⟨hS "state" _ (by gz_schema_field_tac), hS "zalloc" _ (by gz_schema_field_tac),
         hS "zfree" _ (by gz_schema_field_tac), hS "opaque" _ (by gz_schema_field_tac),
         hS "adler" _ (by gz_schema_field_tac)⟩ hdw,
      by rw [readField?_congr_block prog.tags hst_eq]; exact hgzhd,
      ⟨wrap_v, by rw [readIntField?_congr_block prog.tags hst_eq]; exact hwrap_f, hwrap_nz⟩,
      ⟨let ⟨z, hz⟩ := hacc.1; ⟨z, rSN "total_in" _ (by gz_schema_field_tac) _ hz⟩,
       let ⟨z, hz⟩ := hacc.2.1; ⟨z, rSN "total_out" _ (by gz_schema_field_tac) _ hz⟩,
       let ⟨z, hz⟩ := hacc.2.2.1; ⟨z, rSN "adler" _ (by gz_schema_field_tac) _ hz⟩,
       let ⟨z, hz⟩ := hacc.2.2.2; ⟨z, rSI "data_type" _ (by gz_schema_field_tac) _ hz⟩⟩,
      by rw [hX "next" (Or.inr (Or.inl rfl))]; exact hxnext, by rw [hS "next_out" _ (by gz_schema_field_tac)]; exact hno,
      rSN "avail_out" _ (by gz_schema_field_tac) _ havo, hle1, hle2, hbytesO,
      hslack.congr_block hst_eq⟩

end Zlib.Proof.GzwriteApi
