import Zlib.Proof.Gzwrite.Wr.Store

/-! # Invariant transfer with a growing `x.pos` (`Zlib.Proof.GzwriteWrInvT`)

`gzww_inv_transfer`: copy of `gzwInv_transfer` (`GzwriteInvTransfer.lean`) whose `skip`/`pos` premise only asks
for `0 ≤ skip'`, `pos ≤ pos'` and `pos' + skip' ≤ 2^63 - 1` (instead of `skip' + pos' = skip + pos`): the
`state->x.pos += n` stores of `gz_write`, where `skip = 0`. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

theorem gzww_inv_transfer {prog : Prog} {gEnv : Env} {cI cI' : Bool} {m1 m3 : Mem} {gw : GzWitness} {ib : BlockId} {sz : Nat}
    (hinv : GzStateInvBase true true cI prog.tags gEnv m1 gw)
    (hmode : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hX : ∀ fld, (fld = "have" ∨ fld = "next") → readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hSP : ∀ s p, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some s →
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p →
      ∃ s3 p3, readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "skip" = some s3 ∧
        readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p3 ∧
        0 ≤ s3 ∧ 0 ≤ p3 ∧ p3 + s3 ≤ 2 ^ 63 - 1)
    (hS : ∀ fld fd, zStreamSchema.field? fld = some fd → 16 ≤ fd.off →
      readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hgz3 : HeapRwBlock m3 gw.gzBid 248 8)
    (hoth : ∀ b ∈ gw.ownedList, b ≠ gw.gzBid → b ≠ ib → m3.blocks b = m1.blocks b)
    (hib : ∀ blk1, m1.blocks ib = some blk1 → ∃ blk3, m3.blocks ib = some blk3 ∧ BlockMetaEq blk1 blk3 ∧
      (cI' = true →
        ∃ nextIn availIn,
          readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
          readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
          ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
           (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
             ∀ j < availIn, ∃ u : UInt8, blk3.bytes (o + j) = .byte u)))) :
    GzStateInvBase true true cI' prog.tags gEnv m3 gw := by
  rcases hinv with ⟨hnd, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, mode, fd, size, want, direct, again, past, level,
    strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hmw, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨hd1, hxh, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, _, hdir1, hdir0⟩ := hwrite ⟨hpos, rfl⟩
  rw [hin1] at hin_f; cases hin_f
  obtain ⟨s3, p3, hs3, hp3, h6, hpp, h7'⟩ := hSP skip xPos f10 f13
  have h8 : 0 ≤ p3 + (xHave : Int) := by omega
  have h9 : (if true then p3 + (xHave : Int) ≤ 2 ^ 63 - 1 else p3 + (xHave : Int) ≤ 2 ^ 63) := by
    show p3 + (xHave : Int) ≤ 2 ^ 63 - 1
    rw [hxh]; omega
  have h10 : (31153 : Int) = 31153 → 0 ≤ p3 := fun _ => hpp
  have hne_in : ∀ b, b ∈ ({ gw with in? := none } : GzWitness).ownedList → b ≠ ib := fun b hb => gzw_ne_in hnd hinw hb
  have hpa : m3.blocks gw.pathBid = m1.blocks gw.pathBid := hoth _ (by simp [GzWitness.ownedList])
    (fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq]))
    (hne_in _ (by simp [GzWitness.ownedList]))
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h24 hle hne z hz => by
    unfold readIntField? at *; rw [hG fld fd hf h24 hle hne]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf h24 hle hne z hz => by
    unfold readNatField? at *; rw [hG fld fd hf h24 hle hne]; exact hz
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
  refine ⟨hnd, hgz3, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str,
      by rw [hG "path" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hp_fld⟩, ?_,
    31153, fd, sz, want, direct, again, past, level, strat, s3, err, xHave, p3,
    rI "mode" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ hmode, rI "fd" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ f2,
    rN "size" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ hsz, rN "want" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ f4,
    rI "direct" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ f5, rI "again" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ f6,
    rI "past" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ f7, rI "level" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ f8,
    rI "strategy" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ f9, hs3,
    rI "err" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ f11, rXN "have" (Or.inl rfl) _ f12, hp3,
    b1, b2, b3, b4, b5, h6, h7', h8, h9, h10, fun h7 => absurd h7 (by decide), ?_, fun h0 => absurd h0 (by omega),
    fun ⟨_, h7⟩ => absurd h7 (by decide), fun _ => ?_⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg; rw [hG "msg" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hmsg
    | some mb =>
      rw [hmg] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmb_ng : mb ≠ gw.gzBid := fun heq => by
        dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd
        simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
      have hmb : m3.blocks mb = m1.blocks mb := hoth mb (by simp [GzWitness.ownedList, hmg]) hmb_ng
        (hne_in mb (by simp [GzWitness.ownedList, hmg]))
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hG "msg" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hm_fld⟩
  · intro hw; obtain ⟨rst, hrst⟩ := hmw hw; exact ⟨rst, rI "reset" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide) _ hrst⟩
  · obtain ⟨blk3, hb3, hmeta, hinC⟩ := hib inBlk hin_m
    refine ⟨hd1, hxh, ib, blk3, hinw, hb3, hmeta.2.2.2.1.trans hin_k, hmeta.2.2.1.trans hin_p,
      by rw [hmeta.1]; exact hin_sz, by rw [hmeta.2.1]; exact hin_al,
      by rw [hG "in" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hin1,
      hinC,
      hdir1, fun hd0 => ?_⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f,
      hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytesO, hslack⟩ := hdir0 hd0
    have hout_eq : m3.blocks outBid = m1.blocks outBid := hoth outBid (by simp [GzWitness.ownedList, houtw])
      (gw_owned_other_ne hnd (by simp [houtw])).2.1 (hne_in outBid (by simp [GzWitness.ownedList, houtw]))
    have hdw_eq : ∀ b ∈ dw.ownedList, m3.blocks b = m1.blocks b := fun b hb =>
      hoth b (by simp [GzWitness.ownedList, hstrw, GzWitness.streamOwnedList, hb])
        (gw_owned_other_ne hnd (by simp [hstrw, GzWitness.streamOwnedList, hb])).2.1
        (hne_in b (by simp [GzWitness.ownedList, hstrw, GzWitness.streamOwnedList, hb]))
    have hst_eq := hdw_eq dw.stBid (.head _)
    exact ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_eq.trans hout_m, hout_k, hout_p, hout_sz,
      hout_al, by rw [hG "out" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hout_f,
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


theorem gzww_readField_x_hn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {gz : BlockId} {blk : Block}
    (E : OSLocalEffect m m1 os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk) (hd : ∀ r ∈ mr, r.1 = gz → 16 ≤ r.2.1) :
    ∀ fld, (fld = "have" ∨ fld = "next") →
      readField? prog.tags m1 (.ptr gz 0) "gzFile_s" fld = readField? prog.tags m (.ptr gz 0) "gzFile_s" fld := by
  have e0 : (Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int))).toInt.toNat = 0 := by decide
  have e8 : (Int64.ofInt ((0 : Int64).toInt + ((8 : Nat) : Int))).toInt.toNat = 8 := by decide
  intro fld hfld
  rcases hfld with rfl | rfl
  · exact readField?_eq_of_osLocalEffect_ranges E hb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have) (by decide)
      (fun r hr hrb => Or.inr (by rw [e0, sizeofTy_int]; have := hd r hr hrb; exact Nat.le_trans (by decide) this))
  · exact readField?_eq_of_osLocalEffect_ranges E hb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_next) (by decide)
      (fun r hr hrb => Or.inr (by rw [e8, sizeofTy_ptr]; exact hd r hr hrb))

/-- `state->x.pos = p3` (bytes `[16, 24)` of the `gz_state` block) with `skip = 0` and `pos ≤ p3 ≤ GZ_OFF_MAX`. -/
theorem gzww_pos_store {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {c c' : Bool} {m m1 m2 : Mem} {os os1 : OSState} {gA gB : GzWitness} {sz : Nat} {p p3 : Int}
    (F : FrozenGzWriteStepPostCore c prog gEnv m0 os0 m os gA m1 os1 gB)
    (hsz : readNatField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmut : MemMutRange m1 m2 gB.gzBid 16 24)
    (hsk : readIntField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" "skip" = some 0)
    (hp : readIntField? prog.tags m1 (.ptr gB.gzBid 0) "gzFile_s" "pos" = some p)
    (hp3 : readIntField? prog.tags m2 (.ptr gB.gzBid 0) "gzFile_s" "pos" = some p3) (hle : p ≤ p3)
    (hmax : p3 ≤ 2 ^ 63 - 1)
    (hcl : c' = true → ∀ ib blk, gB.in? = some ib → m1.blocks ib = some blk →
      ∃ nextIn availIn,
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
         (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
           ∀ j < availIn, ∃ u : UInt8, blk.bytes (o + j) = .byte u))) :
    FrozenGzWriteStepPostCore c' prog gEnv m0 os0 m os gA m2 os1 gB ∧
    (∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off →
      readField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" fld) ∧
    (∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m2 (.ptr gB.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" fld) := by
  have hpre1 := gzww_pre_of_post F.1
  obtain ⟨hlib1, hinv1, hmode1, hfresh1, _, _⟩ := hpre1
  have b10' : (31153 : Int) = 31153 → 0 ≤ p := by
    rcases id hinv1 with ⟨_, _, _, _, mode, _, _, _, _, _, _, _, _, _, _, _, xPos, f1, _, _, _, _, _, _, _, _, _,
      _, _, f13, _, _, _, _, _, _, _, _, _, b10, _⟩
    rw [hmode1] at f1; cases f1; rw [hp] at f13; cases f13; exact b10
  obtain ⟨ib, inBlk, hinw, hin_m, _, hin1⟩ := gzww_in_field hinv1 hmode1 hsz hpos
  obtain ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ := hinv1.2.1
  have hgz_own : gB.gzBid ∈ gB.ownedList := by simp [GzWitness.ownedList]
  have hgz_ne_err : gB.gzBid ≠ os1.errnoBlk := by
    rw [hlib1.2.2.errnoBlkEq]; exact (hfresh1 _ hgz_own).2
  have hgz_ib : gB.gzBid ≠ ib := gzw_ne_in hinv1.1 hinw (by simp [GzWitness.ownedList])
  have E : OSLocalEffect m1 m2 os1 os1 [(gB.gzBid, 16, 24)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m1 os1 [(gB.gzBid, 16, 24)]).step_range_mem hmut (by simp [hgz_m]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off →
      readField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => readField?_gz_of_osLocalEffect h E hgz_m hgz_ne_err id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inl (by dsimp only; omega))
  have hX := gzww_readField_x_hn h E hgz_m hgz_ne_err
    (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hS : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m2 (.ptr gB.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E hgz_m hgz_ne_err id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hmode2 : readIntField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at *; rw [hG "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode1
  obtain ⟨gzBlk2, hgz2, hmeta2, _⟩ := hmut.2.2 gzBlk hgz_m
  have hinv2 : GzStateInvBase true true c' prog.tags gEnv m2 gB :=
    gzww_inv_transfer hinv1 hmode1 hsz hpos hin1
      (fun fld fd hf h24 _ _ => hG fld fd hf h24) hX
      (fun s p' hs hp' => by
        rw [hsk] at hs; cases hs; rw [hp] at hp'; cases hp'
        refine ⟨0, p3, ?_, hp3, Int.le_refl _, by have := b10' rfl; omega, by omega⟩
        unfold readIntField? at hsk ⊢; rw [hG "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsk)
      (fun fld fd hf _ => hS fld fd hf)
      ⟨gzBlk2, hgz2, hmeta2.2.2.2.1.trans hgz_k, hmeta2.2.2.1.trans hgz_p, by rw [hmeta2.1]; exact hgz_sz,
        by rw [hmeta2.2.1]; exact hgz_al⟩
      (fun b _ hb _ => hmut.2.1 b hb)
      (fun blk1 hb1 => ⟨blk1, by rw [hmut.2.1 ib hgz_ib.symm]; exact hb1, BlockMetaEq.refl _, fun hc => by
        rw [hin_m] at hb1; cases hb1
        obtain ⟨nI, aI, h1, h2, h3⟩ := hcl hc ib inBlk hinw hin_m
        refine ⟨nI, aI, by rw [hS "next_in" _ (by gz_schema_field_tac)]; exact h1, ?_, h3⟩
        unfold readNatField? at h2 ⊢; rw [hS "avail_in" _ (by gz_schema_field_tac)]; exact h2⟩)
  have S := gzw_frozenStep_local (gzww_pre_of_post F.1) E
    (fun b ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; rw [← hrb]; exact hgz_own)
    hinv2 hmode2 (gzStrmMsgSafe_of_write hmode2)
  exact ⟨gzw_frozenStepPost_trans F S, hG, hS⟩

/-- `gzww_pos_store` with `0 ≤ p3` in place of `pos ≤ p3` (a decreasing store, e.g. `x.pos -= len`). -/
theorem gzww_pos_store0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {c c' : Bool} {m m1 m2 : Mem} {os os1 : OSState} {gA gB : GzWitness} {sz : Nat} {p p3 : Int}
    (F : FrozenGzWriteStepPostCore c prog gEnv m0 os0 m os gA m1 os1 gB)
    (hsz : readNatField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmut : MemMutRange m1 m2 gB.gzBid 16 24)
    (hsk : readIntField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" "skip" = some 0)
    (hp : readIntField? prog.tags m1 (.ptr gB.gzBid 0) "gzFile_s" "pos" = some p)
    (hp3 : readIntField? prog.tags m2 (.ptr gB.gzBid 0) "gzFile_s" "pos" = some p3) (hle : 0 ≤ p3)
    (hmax : p3 ≤ 2 ^ 63 - 1)
    (hcl : c' = true → ∀ ib blk, gB.in? = some ib → m1.blocks ib = some blk →
      ∃ nextIn availIn,
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
         (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
           ∀ j < availIn, ∃ u : UInt8, blk.bytes (o + j) = .byte u))) :
    FrozenGzWriteStepPostCore c' prog gEnv m0 os0 m os gA m2 os1 gB ∧
    (∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off →
      readField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" fld) ∧
    (∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m2 (.ptr gB.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" fld) := by
  have hpre1 := gzww_pre_of_post F.1
  obtain ⟨hlib1, hinv1, hmode1, hfresh1, _, _⟩ := hpre1
  obtain ⟨ib, inBlk, hinw, hin_m, _, hin1⟩ := gzww_in_field hinv1 hmode1 hsz hpos
  obtain ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ := hinv1.2.1
  have hgz_own : gB.gzBid ∈ gB.ownedList := by simp [GzWitness.ownedList]
  have hgz_ne_err : gB.gzBid ≠ os1.errnoBlk := by
    rw [hlib1.2.2.errnoBlkEq]; exact (hfresh1 _ hgz_own).2
  have hgz_ib : gB.gzBid ≠ ib := gzw_ne_in hinv1.1 hinw (by simp [GzWitness.ownedList])
  have E : OSLocalEffect m1 m2 os1 os1 [(gB.gzBid, 16, 24)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m1 os1 [(gB.gzBid, 16, 24)]).step_range_mem hmut (by simp [hgz_m]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off →
      readField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => readField?_gz_of_osLocalEffect h E hgz_m hgz_ne_err id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inl (by dsimp only; omega))
  have hX := gzww_readField_x_hn h E hgz_m hgz_ne_err
    (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hS : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m2 (.ptr gB.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E hgz_m hgz_ne_err id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hmode2 : readIntField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at *; rw [hG "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode1
  obtain ⟨gzBlk2, hgz2, hmeta2, _⟩ := hmut.2.2 gzBlk hgz_m
  have hinv2 : GzStateInvBase true true c' prog.tags gEnv m2 gB :=
    gzww_inv_transfer hinv1 hmode1 hsz hpos hin1
      (fun fld fd hf h24 _ _ => hG fld fd hf h24) hX
      (fun s p' hs hp' => by
        rw [hsk] at hs; cases hs; rw [hp] at hp'; cases hp'
        refine ⟨0, p3, ?_, hp3, Int.le_refl _, hle, by omega⟩
        unfold readIntField? at hsk ⊢; rw [hG "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsk)
      (fun fld fd hf _ => hS fld fd hf)
      ⟨gzBlk2, hgz2, hmeta2.2.2.2.1.trans hgz_k, hmeta2.2.2.1.trans hgz_p, by rw [hmeta2.1]; exact hgz_sz,
        by rw [hmeta2.2.1]; exact hgz_al⟩
      (fun b _ hb _ => hmut.2.1 b hb)
      (fun blk1 hb1 => ⟨blk1, by rw [hmut.2.1 ib hgz_ib.symm]; exact hb1, BlockMetaEq.refl _, fun hc => by
        rw [hin_m] at hb1; cases hb1
        obtain ⟨nI, aI, h1, h2, h3⟩ := hcl hc ib inBlk hinw hin_m
        refine ⟨nI, aI, by rw [hS "next_in" _ (by gz_schema_field_tac)]; exact h1, ?_, h3⟩
        unfold readNatField? at h2 ⊢; rw [hS "avail_in" _ (by gz_schema_field_tac)]; exact h2⟩)
  have S := gzw_frozenStep_local (gzww_pre_of_post F.1) E
    (fun b ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; rw [← hrb]; exact hgz_own)
    hinv2 hmode2 (gzStrmMsgSafe_of_write hmode2)
  exact ⟨gzw_frozenStepPost_trans F S, hG, hS⟩

end Zlib.Proof.GzwriteWr
