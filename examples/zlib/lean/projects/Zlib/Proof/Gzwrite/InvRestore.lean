import Zlib.Proof.Gzwrite.Base

/-! # Restoring the full `GZ_WRITE` invariant after `next_in = in` (`Zlib.Proof.GzwriteInvRestore`)

`gzwInv_restore`: from the relaxed invariant (`checkWriteIn = false`, as left by `gz_comp`) in `m1` and a
memory `m3` that agrees with `m1` on every `gz_state` field below `strm`, on `x`, on every `z_stream`
field except `next_in`, and on every owned block other than `gz` and `in` (whose metadata is kept), with
`next_in = in` and `avail_in = a ≤ 2 * size` bytes initialised in `in`, the full invariant holds in `m3`.
Used by `gz_vacate`, `gz_zero` and `gz_write` whenever they reset `next_in` to `state->in`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzw_in_not_mem {gw : GzWitness} {ib : BlockId} (hnd : gw.ownedList.Nodup) (hib : gw.in? = some ib) :
    ib ∉ ({ gw with in? := none } : GzWitness).ownedList := by
  have hp : gw.ownedList.Perm (ib :: ({ gw with in? := none } : GzWitness).ownedList) := by
    simp only [GzWitness.ownedList, hib, Option.toList_some, Option.toList_none, List.append_nil, List.append_assoc,
      List.cons_append]
    exact (((List.perm_middle).cons _).cons _).trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
  exact (List.nodup_cons.mp (hp.nodup_iff.mp hnd)).1

/-- Every owned block other than `in` is a member of `{gw with in? := none}.ownedList`. -/
theorem gzw_ne_in {gw : GzWitness} {ib : BlockId} (hnd : gw.ownedList.Nodup) (hib : gw.in? = some ib) {b : BlockId}
    (hb : b ∈ ({ gw with in? := none } : GzWitness).ownedList) : b ≠ ib := fun h => gzw_in_not_mem hnd hib (h ▸ hb)

theorem gzw_readField_x_of_memMutRange {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat} {blk : Block}
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk) (hne : b ≠ os.errnoBlk) (hlo : 24 ≤ lo)
    (fld : String) (hf : fld = "have" ∨ fld = "next" ∨ fld = "pos") :
    readField? prog.tags m' (.ptr b 0) "gzFile_s" fld = readField? prog.tags m (.ptr b 0) "gzFile_s" fld := by
  rcases hf with rfl | rfl | rfl
  · unfold readField?; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq]
    simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
    rw [readVal_eq_of_memMutRange hmut hb hne (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ lo; omega))]
  · unfold readField?; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq]
    simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
    rw [readVal_eq_of_memMutRange hmut hb hne (by decide) (Or.inr (by rw [sizeofTy_ptr]; change 8 + 8 ≤ lo; omega))]
  · have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
      rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
    unfold readField?; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_pos, ← h.base.prog_tags_eq]
    simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
    rw [readVal_eq_of_memMutRange hmut hb hne (by decide) (Or.inr (by rw [h8]; change 16 + 8 ≤ lo; omega))]

/-- In write mode with `size > 0`, the `in` field names the witness's `in` buffer. -/
theorem gzw_in_of_field {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {ib : BlockId} {sz : Nat}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin : readField? tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0)) :
    gw.in? = some ib ∧ ∃ blk, m.blocks ib = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧ 2 * sz ≤ blk.size := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨_, _, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, _, hin_f, _⟩ := hwrite ⟨hpos, rfl⟩
  rw [hin] at hin_f; cases hin_f
  exact ⟨hinw, inBlk, hin_m, hin_k, hin_p, hin_sz⟩

theorem gzwInv_restore {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) {m1 m3 : Mem} {gw : GzWitness} {ib : BlockId} {sz a : Nat}
    (hinv : GzStateInvBase true true false prog.tags gEnv m1 gw)
    (hmode : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hX : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") → readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hS : ∀ fld fd, zStreamSchema.field? fld = some fd → 8 ≤ fd.off →
      readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hgz3 : HeapRwBlock m3 gw.gzBid 248 8)
    (hoth : ∀ b ∈ gw.ownedList, b ≠ gw.gzBid → b ≠ ib → m3.blocks b = m1.blocks b)
    (hib : ∀ blk1, m1.blocks ib = some blk1 →
      ∃ blk3, m3.blocks ib = some blk3 ∧ BlockMetaEq blk1 blk3 ∧ ∀ j < a, ∃ u : UInt8, blk3.bytes j = .byte u)
    (hni3 : readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0))
    (hav3 : readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a)
    (ha : a ≤ 2 * sz) :
    GzStateInvBase true true true prog.tags gEnv m3 gw := by
  rcases hinv with ⟨hnd, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, mode, fd, size, want, direct, again, past, level,
    strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hmw, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨hd1, hxh, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, _, hdir1, hdir0⟩ := hwrite ⟨hpos, rfl⟩
  rw [hin1] at hin_f; cases hin_f
  have hne_in : ∀ b, b ∈ ({ gw with in? := none } : GzWitness).ownedList → b ≠ ib := fun b hb => gzw_ne_in hnd hinw hb
  have hpa : m3.blocks gw.pathBid = m1.blocks gw.pathBid := hoth _ (by simp [GzWitness.ownedList])
    (fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq]))
    (hne_in _ (by simp [GzWitness.ownedList]))
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf hle z hz => by
    unfold readIntField? at *; rw [hG fld fd hf hle]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf hle z hz => by
    unfold readNatField? at *; rw [hG fld fd hf hle]; exact hz
  have rXI : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") → ∀ z, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = some z := fun fld hfl z hz => by
    unfold readIntField? at *; rw [hX fld hfl]; exact hz
  have rXN : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") → ∀ z, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = some z := fun fld hfl z hz => by
    unfold readNatField? at *; rw [hX fld hfl]; exact hz
  have rSN : ∀ fld fd, zStreamSchema.field? fld = some fd → 8 ≤ fd.off → ∀ z,
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld = some z →
      readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = some z := fun fld fd hf hle z hz => by
    unfold readNatField? at *; rw [hS fld fd hf hle]; exact hz
  have rSI : ∀ fld fd, zStreamSchema.field? fld = some fd → 8 ≤ fd.off → ∀ z,
      readIntField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld = some z →
      readIntField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = some z := fun fld fd hf hle z hz => by
    unfold readIntField? at *; rw [hS fld fd hf hle]; exact hz
  refine ⟨hnd, hgz3, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str,
      by rw [hG "path" _ (by gz_schema_field_tac) (by decide)]; exact hp_fld⟩, ?_,
    31153, fd, sz, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    rI "mode" _ (by gz_schema_field_tac) (by decide) _ hmode, rI "fd" _ (by gz_schema_field_tac) (by decide) _ f2,
    rN "size" _ (by gz_schema_field_tac) (by decide) _ hsz, rN "want" _ (by gz_schema_field_tac) (by decide) _ f4,
    rI "direct" _ (by gz_schema_field_tac) (by decide) _ f5, rI "again" _ (by gz_schema_field_tac) (by decide) _ f6,
    rI "past" _ (by gz_schema_field_tac) (by decide) _ f7, rI "level" _ (by gz_schema_field_tac) (by decide) _ f8,
    rI "strategy" _ (by gz_schema_field_tac) (by decide) _ f9, rI "skip" _ (by gz_schema_field_tac) (by decide) _ f10,
    rI "err" _ (by gz_schema_field_tac) (by decide) _ f11, rXN "have" (Or.inl rfl) _ f12, rXI "pos" (Or.inr (Or.inr rfl)) _ f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, fun h7 => absurd h7 (by decide), ?_, fun h0 => absurd h0 (by omega),
    fun ⟨_, h7⟩ => absurd h7 (by decide), fun _ => ?_⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg; rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hmsg
    | some mb =>
      rw [hmg] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmb_ng : mb ≠ gw.gzBid := fun heq => by
        dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd
        simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
      have hmb : m3.blocks mb = m1.blocks mb := hoth mb (by simp [GzWitness.ownedList, hmg]) hmb_ng
        (hne_in mb (by simp [GzWitness.ownedList, hmg]))
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hm_fld⟩
  · intro hw; obtain ⟨rst, hrst⟩ := hmw hw; exact ⟨rst, rI "reset" _ (by gz_schema_field_tac) (by decide) _ hrst⟩
  · obtain ⟨blk3, hb3, hmeta, hbytes⟩ := hib inBlk hin_m
    refine ⟨hd1, hxh, ib, blk3, hinw, hb3, hmeta.2.2.2.1.trans hin_k, hmeta.2.2.1.trans hin_p,
      by rw [hmeta.1]; exact hin_sz, by rw [hmeta.2.1]; exact hin_al,
      by rw [hG "in" _ (by gz_schema_field_tac) (by decide)]; exact hin1,
      fun _ => ⟨.ptr ib 0, a, hni3, hav3, Or.inr ⟨0, rfl, by omega, fun j hj => by rw [Nat.zero_add]; exact hbytes j hj⟩⟩,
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
      hout_al, by rw [hG "out" _ (by gz_schema_field_tac) (by decide)]; exact hout_f,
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
      by rw [hX "next" (Or.inr (Or.inl rfl))]; exact hxnext, by rw [hS "next_out" _ (by gz_schema_field_tac) (by decide)]; exact hno,
      rSN "avail_out" _ (by gz_schema_field_tac) (by decide) _ havo, hle1, hle2, hbytesO,
      hslack.congr_block hst_eq⟩

/-- Step composition: the relaxed step post of a callee (e.g. `gz_comp`) followed by an update of the `in`
buffer bytes `[0, a)` (`memmove`, or nothing) and the `next_in = in` store yields the full step post. -/
theorem gzwStepPost_restore {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m1 m2 m3 : Mem} {os os1 : OSState} {gA gB : GzWitness}
    {ib : BlockId} {sz a : Nat}
    (P : GzWriteStepPostCore false prog gEnv m0 os0 m os gA m1 os1 gB)
    (hsz : readNatField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin1 : readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hav1 : readNatField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" "avail_in" = some a) (ha : a ≤ 2 * sz)
    (hmut12 : MemMutRange m1 m2 ib 0 a)
    (hbytes2 : ∀ blk2, m2.blocks ib = some blk2 → ∀ j < a, ∃ u : UInt8, blk2.bytes j = .byte u)
    (hmut23 : MemMutRange m2 m3 gB.gzBid 136 144)
    (hni3 : readField? prog.tags m3 (.ptr gB.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0)) :
    GzWriteStepPostCore true prog gEnv m0 os0 m os gA m3 os1 gB ∧
    (FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gA m1 os1 gB →
      FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gA m3 os1 gB) ∧
    (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m3 (.ptr gB.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" fld) ∧
    (∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m3 (.ptr gB.gzBid 0) "gzFile_s" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gzFile_s" fld) ∧
    (∀ fld fd, zStreamSchema.field? fld = some fd → 8 ≤ fd.off →
      readField? prog.tags m3 (.ptr gB.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" fld) := by
  obtain ⟨hlib1, herr, hbud, hbid, hpid, hinv1, hmode1, hfresh, hnew, hstr1, hstr2, hfp1, hspp1, hnhl1, _⟩ := P
  have hnd := hinv1.1
  obtain ⟨hinw, inBlk, hin_m, hin_k, _, _⟩ := gzw_in_of_field hinv1 hmode1 hsz hpos hin1
  have hgz_ib : gB.gzBid ≠ ib := gzw_ne_in hnd hinw (by simp [GzWitness.ownedList])
  obtain ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ := hinv1.2.1
  have hgz_own : gB.gzBid ∈ gB.ownedList := by simp [GzWitness.ownedList]
  have hib_own : ib ∈ gB.ownedList := by simp [GzWitness.ownedList, hinw]
  have hgz_ne_err : gB.gzBid ≠ os1.errnoBlk := by
    rw [hlib1.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  have hib_ne_err : ib ≠ os1.errnoBlk := by
    rw [hlib1.2.2.errnoBlkEq]; exact (hfresh _ hib_own).2
  have hgz2 : m2.blocks gB.gzBid = m1.blocks gB.gzBid := hmut12.2.1 _ hgz_ib
  have hoth13 : ∀ x, x ≠ gB.gzBid → x ≠ ib → m3.blocks x = m1.blocks x :=
    fun x h1 h2 => (hmut23.2.1 x h1).trans (hmut12.2.1 x h2)
  have hgz2' : m2.blocks gB.gzBid = some gzBlk := hgz2.trans hgz_m
  have heff23 : OSLocalEffect m2 m3 os1 os1 [(gB.gzBid, 136, 144)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m2 os1 [(gB.gzBid, 136, 144)]).step_range_mem hmut23 (by simp [hgz2']) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m3 (.ptr gB.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => by
      rw [readField?_gz_of_osLocalEffect h heff23 hgz2' hgz_ne_err id (fun _ => rfl) hf
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr hle),
        readField?_congr_block prog.tags hgz2]
  have hX : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m3 (.ptr gB.gzBid 0) "gzFile_s" fld = readField? prog.tags m1 (.ptr gB.gzBid 0) "gzFile_s" fld :=
    fun fld hf => by
      rw [gzw_readField_x_of_memMutRange h hmut23 hgz2' hgz_ne_err (by decide) fld hf, readField?_congr_block prog.tags hgz2]
  have hS : ∀ fld fd, zStreamSchema.field? fld = some fd → 8 ≤ fd.off →
      readField? prog.tags m3 (.ptr gB.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m1 (.ptr gB.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf hle => by
      rw [readField?_strm_of_osLocalEffect h heff23 hgz2' hgz_ne_err id (fun _ => rfl) hf
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inl (by dsimp only; omega)),
        readField?_congr_block prog.tags hgz2]
  have hmode3 : readIntField? prog.tags m3 (.ptr gB.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at *; rw [hG "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode1
  have hav3 : readNatField? prog.tags m3 (.ptr gB.gzBid 136) "z_stream_s" "avail_in" = some a := by
    unfold readNatField? at *; rw [hS "avail_in" _ (by gz_schema_field_tac) (by decide)]; exact hav1
  obtain ⟨gzBlk3, hgz3, hmeta3, _⟩ := hmut23.2.2 gzBlk hgz2'
  have hinv3 : GzStateInvBase true true true prog.tags gEnv m3 gB :=
    gzwInv_restore h hinv1 hmode1 hsz hpos hin1 hG hX hS
      ⟨gzBlk3, hgz3, hmeta3.2.2.2.1.trans hgz_k, hmeta3.2.2.1.trans hgz_p, by rw [hmeta3.1]; exact hgz_sz,
        by rw [hmeta3.2.1]; exact hgz_al⟩
      (fun b _ h1 h2 => hoth13 b h1 h2)
      (fun blk1 hb1 => by
        obtain ⟨blk2, hb2, hmeta2, _⟩ := hmut12.2.2 blk1 hb1
        exact ⟨blk2, (hmut23.2.1 ib hgz_ib.symm).trans hb2, hmeta2, hbytes2 blk2 hb2⟩)
      hni3 hav3 ha
  -- frame facts for `m1 → m3`: only `gz` and `ib` change, both heap blocks of `gB` that exist in `m1`
  obtain ⟨ibBlk3, hib3, hibmeta⟩ : ∃ blk3, m3.blocks ib = some blk3 ∧ BlockMetaEq inBlk blk3 := by
    obtain ⟨blk2, hb2, hmeta2, _⟩ := hmut12.2.2 inBlk hin_m
    exact ⟨blk2, (hmut23.2.1 ib hgz_ib.symm).trans hb2, hmeta2⟩
  have hnew13 : ∀ b blk, m1.blocks b = none → m3.blocks b = some blk → False := fun b blk h1 h3 => by
    by_cases hb1 : b = gB.gzBid
    · subst hb1; rw [hgz_m] at h1; cases h1
    by_cases hb2 : b = ib
    · subst hb2; rw [hin_m] at h1; cases h1
    rw [hoth13 b hb1 hb2, h1] at h3; cases h3
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os1 := by
    obtain ⟨eblk, heblk, hesz, heal, heperm, hekind⟩ := hlib1.2.2.errnoValid
    refine LibGlobalsOk.of_framePreserved hlib1 (modSet := fun b => b = gB.gzBid ∨ b = ib)
      ⟨fun b _ hn => hoth13 b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)),
       fun b blk h1 h3 _ => (hnew13 b blk h1 h3).elim⟩
      (fun b hm0 _ hc => hc.elim
        (fun e => by subst e; have := (hfresh _ hgz_own).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0)
        (fun e => by subst e; have := (hfresh _ hib_own).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0))
      rfl ⟨eblk, (hoth13 _ (Ne.symm hgz_ne_err) (Ne.symm hib_ne_err)).trans heblk, hesz, heal, heperm, hekind⟩
  have hstr3 : OsStrerrorValid m0 m3 os1 (fun b => b ∈ gB.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hstr1 b hb
    exact ⟨h1, h2, h3, blk, (hoth13 b (fun e => h1 (e ▸ hgz_own)) (fun e => h1 (e ▸ hib_own))).trans hblk, hk, hp⟩
  have hfp3 : FramePreserved m m3 (fun b =>
      b ∈ gA.ownedList ∨ b ∈ gB.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os1.strerrorBlk = some b) :=
    ⟨fun b hs hn => by
      rw [hoth13 b (fun e => hn (Or.inr (Or.inl (e ▸ hgz_own)))) (fun e => hn (Or.inr (Or.inl (e ▸ hib_own))))]
      exact hfp1.1 b hs hn,
     fun b blk h0 h3 hn => by
      have h1 : m1.blocks b = some blk := by
        rw [← hoth13 b (fun e => hn (Or.inr (Or.inl (e ▸ hgz_own)))) (fun e => hn (Or.inr (Or.inl (e ▸ hib_own))))]; exact h3
      exact hfp1.2 b blk h0 h1 hn⟩
  have hspp3 : StackPostPreserved m m3 (fun _ => False) := by
    refine ⟨Nat.le_trans hspp1.1 (Nat.le_trans hmut12.1 hmut23.1), fun b blk hb hk => ?_⟩
    obtain ⟨hk1, blk', hb1', hk1'⟩ := hspp1.2 b blk hb hk
    have hne1 : b ≠ gB.gzBid := fun e => by subst e; rw [hgz_m] at hb1'; cases hb1'; rw [hgz_k] at hk1'; cases hk1'
    have hne2 : b ≠ ib := fun e => by subst e; rw [hin_m] at hb1'; cases hb1'; rw [hin_k] at hk1'; cases hk1'
    rw [hoth13 b hne1 hne2]
    exact ⟨hk1, blk', hb1', hk1'⟩
  have hnhl3 : NoHeapLeak m m3 (fun b => b ∈ gB.ownedList) := fun b blk h3 hk => by
    by_cases hb1 : b = gB.gzBid
    · exact Or.inr (hb1 ▸ hgz_own)
    by_cases hb2 : b = ib
    · exact Or.inr (hb2 ▸ hib_own)
    rw [hoth13 b hb1 hb2] at h3; exact hnhl1 b blk h3 hk
  refine ⟨⟨hlib3, herr, hbud, hbid, hpid, hinv3, hmode3, hfresh, hnew, hstr3, hstr2, hfp3, hspp3, hnhl3,
    gzStrmMsgSafe_of_write hmode3⟩, ?_, hG, hX, hS⟩
  rintro ⟨_, mr, mb, heff01, hmod⟩
  have hin1s : (m1.blocks ib).isSome = true := by simp [hin_m]
  have heff13 : OSLocalEffect m1 m3 os1 os1 [(ib, 0, a), (gB.gzBid, 136, 144)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (((OSLocalEffect.refl_mr m1 os1 [(ib, 0, a), (gB.gzBid, 136, 144)]).step_range_mem hmut12 hin1s (.head _)
      (Nat.le_refl _) (Nat.le_refl _)).step_range_mem hmut23 (by simp [hgz2']) (.tail _ (.head _))
      (Nat.le_refl _) (Nat.le_refl _))
  refine ⟨⟨hlib3, herr, hbud, hbid, hpid, hinv3, hmode3, hfresh, hnew, hstr3, hstr2, hfp3, hspp3, hnhl3,
    gzStrmMsgSafe_of_write hmode3⟩, mr ++ [(ib, 0, a), (gB.gzBid, 136, 144)],
    fun b => mb b ∨ False ∨ ((m.blocks b).isNone = true ∧ (b ∈ gB.ownedList ∧ b ∉ gA.ownedList)),
    ((heff01.trans heff13).mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h.elim (fun h => h.1) False.elim)).congr_freed
      (fun _ => ⟨fun h => h.elim id (fun h => h.1.elim), Or.inl⟩), ?_⟩
  intro b hb
  rcases hb with ⟨r, hr, hrb⟩ | hb
  · rcases List.mem_append.mp hr with hr | hr
    · exact hmod b (Or.inl ⟨r, hr, hrb⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inr (hrb ▸ hib_own)
      · exact Or.inr (hrb ▸ hgz_own)
  · rcases hb with hb | hb | hb
    · exact hmod b (Or.inr hb)
    · exact hb.elim
    · exact Or.inr hb.2.1

end Zlib.Proof
